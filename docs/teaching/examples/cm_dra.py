# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
# This source code is licensed under the license in the root of this repository.
"""Fit Morales et al. (2009), Table 4. Usage: python3 cm_dra.py viz.tsv (requires NumPy)."""

import sys
from pathlib import Path

import numpy as np

PERIOD = 1.268389985  # days; Table 8
EPOCH = 2448042.327214  # HJED (TT); Table 8 mean ephemeris, not a measured conjunction
GM_SUN = 1.3271244e20  # nominal solar mass parameter, m^3/s^2
LABELS = ('gamma', 'K1', 'K2', 'q', 'Mtotal sin^3 i', 'M1 sin^3 i', 'M2 sin^3 i')


def read_table(path):
    lines = Path(path).read_text().splitlines()
    header = 'HJED\tHRV1\te_HRV1\tHRV2\te_HRV2'
    start = lines.index(header) + 3  # skip the header, units and underlines
    rows = np.array([list(map(float, line.split())) for line in lines[start:]
                     if line.strip() and not line.startswith('#')])
    if rows.shape != (233, 5) or not np.isfinite(rows).all() or np.any(rows[:, [2, 4]] <= 0):
        raise ValueError('Expected all 233 finite Table 4 rows and positive velocity errors')
    return rows.T


def solve(x, speeds, harmonic=False):
    """Shared phase, opposite velocities, positive semiamplitudes; one rms per star."""
    y = speeds.ravel()
    zero = np.zeros_like(x)
    p = np.array([-118., 70., 80., 0.] + ([0., 0.] if harmonic else []))
    weight = np.ones_like(y)
    for stage in range(2):  # preliminary unweighted fit; then one residual scale per component
        for _ in range(20):
            angle = x + p[3]
            f = -np.sin(angle)
            extra = [np.cos(2*x), np.sin(2*x)] if harmonic else []
            for coefficient, basis in zip(p[4:], extra):
                f = f + coefficient * basis
            model = p[0] + np.r_[p[1]*f, -p[2]*f]
            deriv = lambda b: np.r_[p[1]*b, -p[2]*b]
            jac = np.column_stack([np.ones_like(y), np.r_[f, zero], np.r_[zero, -f],
                                   deriv(-np.cos(angle))] + [deriv(b) for b in extra])
            step, _, rank, _ = np.linalg.lstsq(weight[:, None]*jac, weight*(y-model), rcond=None)
            if rank != len(p):
                raise ValueError('Phase coverage does not determine all parameters')
            p += step
            if np.max(np.abs(step)) < 1e-9:
                break
        else:
            raise RuntimeError('Fit did not converge')
        rms = np.sqrt(np.mean((y-model).reshape(2, -1)**2, axis=1))
        if stage == 0:
            weight = np.repeat(1/np.maximum(rms, 1e-9), len(x))
    return p, rms


def results(p):
    gamma, k1, k2 = p[:3]
    q = k1/k2
    # A second harmonic is a small-e diagnostic, not a full Keplerian solution.
    # Keep the mass conversion circular in both fits to isolate the change in K.
    mt = PERIOD * 86400 * (1000*(k1+k2))**3 / (2*np.pi*GM_SUN)
    return np.array([gamma, k1, k2, q, mt, mt/(1+q), mt*q/(1+q), *p[4:]])


def analyze(path):
    t, v1, _, v2, _ = read_table(path)
    phase = ((t-EPOCH)/PERIOD) % 1
    distance = np.minimum.reduce([phase, 1-phase, np.abs(phase-0.5)])
    keep = distance >= 0.03
    x, speeds = 2*np.pi*phase, np.array([v1, v2])
    night = np.floor(t-0.3)  # a daytime boundary for these Arizona exposures
    nights = np.unique(night[keep])
    print(f'{len(t)} epochs; {keep.sum()} retained; {len(nights)} retained nights')
    for harmonic in (False, True):
        def fit(mask):
            p, rms = solve(x[mask], speeds[:, mask], harmonic)
            return results(p), rms
        estimate, rms = fit(keep)
        deletes = np.array([fit(keep & (night != n))[0] for n in nights])
        err = deletes.std(axis=0, ddof=0)*np.sqrt(len(nights)-1)
        print('fundamental + second harmonic' if harmonic else 'circular')
        for label, val, se in zip(LABELS + ('cosine harmonic', 'sine harmonic'), estimate, err):
            print(f'  {label:20s} {val:10.5f} +/- {se:.5f}')
        print(f'  rms (km/s): {rms[0]:.3f}, {rms[1]:.3f}')
        if harmonic:
            print(f'  relative harmonic amplitude: {np.hypot(*estimate[-2:]):.5f}')
    for window in (0., 0.05, 0.08):
        use = distance >= window
        p, _ = solve(x[use], speeds[:, use])
        print(f'phase cut {window:.2f}: {use.sum()} epochs, K1={p[1]:.3f}, K2={p[2]:.3f}')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('Usage: python3 cm_dra.py viz.tsv')
    analyze(sys.argv[1])

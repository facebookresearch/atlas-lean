# Phase, group and front velocity for the dispersion relation $\omega^2 = c^2k^2 + \omega_c^2$

For waves with $\omega^2 = c^2k^2 + \omega_c^2$, as in a waveguide above cutoff or a cold plasma, the phase velocity exceeds $c$, the group velocity is below $c$, their product is $c^2$, and the leading edge of a signal still moves at exactly $c$.

Let $c > 0$ and $\omega_c > 0$, and let $\omega(k) = \sqrt{c^2k^2 + \omega_c^2}$ for $k > 0$. Then

$$v_p(k) = \frac{\omega(k)}{k} > c, \qquad v_g(k) = \frac{d\omega}{dk} = \frac{c^2k}{\omega(k)} < c, \qquad v_p\,v_g = c^2,$$

with $v_p \to \infty$, $v_g \to 0$ as $k \to 0^+$ (at cutoff) and $v_p, v_g \to c$ as $k \to \infty$. In terms of frequency, for $\omega > \omega_c$, $v_g = c\sqrt{1 - \omega_c^2/\omega^2}$.

The same relation is that of the Klein–Gordon equation $c^{-2}\partial_t^2 u - \nabla^2 u + (\omega_c/c)^2 u = f$. Its retarded solution with a source $f$ supported in a set $K$ vanishes outside the causal future of $K$, the set of points reachable from $K$ at speed at most $c$: a disturbance's front moves at $c$, although its phase moves faster and its envelope slower.

## Depends on

None.

## Proof depends on

None.

## Expansion

This is a formalization task.

- Existing Lean: PhyslibAlpha proves the causal support of the retarded Klein–Gordon solution, with the speed of light set to one, [`KleinGordon.solution_eq_zero_of_not_mem_causalFuture`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalFieldTheory/KleinGordon/FinitePropagation.lean#L687).
- Acceptance: the velocity identities and limits are one statement; the front statement is stated for the electromagnetic setting by rescaling to $c = 1$, with the cutoff frequency as the mass parameter, and cites the PhyslibAlpha result as its counterpart rather than reproving it. Which physical system has this relation (the TE$_{10}$ mode, with $\omega_c = \pi c/a$, or a plasma, with $\omega_c = \omega_p$) is a separate statement.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 24-4, Eqs. (24.25)–(24.28); free online edition, California Institute of Technology, [Chapter 24](https://www.feynmanlectures.caltech.edu/II_24.html).
- D. Tong, *Lectures on Electromagnetism*, University of Cambridge, [Section 4, “Electrodynamics”](https://www.damtp.cam.ac.uk/user/tong/em/em3.pdf), Section 4.3.

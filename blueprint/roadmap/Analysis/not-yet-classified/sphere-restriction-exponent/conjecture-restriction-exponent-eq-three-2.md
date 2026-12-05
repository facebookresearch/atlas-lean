# Conjecture Restriction Exponent Eq Three holds

Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
conjectureRestrictionExponentEqThree: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension,
C46 = inf of finite admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n =
3, a = infinity (conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical
(extension of the constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs
(exp(i x.w) vs exp(-2 pi i < x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff
measure; both changes are dilation/constant factors and do not affect admissibility.
SteinTomasL2Estimate (L^2 -> L^4) is the classical Tomas-Stein endpoint, not the strict Lean
range. The exponent conjecture only needs the strict range, which the Lean theorem covers; the
remaining targets are classical published bounds. Normalization equivalence is a routine
rescaling not itself formalized. Replayed Lean strict-range extension estimate (n = 3, a =
infinity, every b > 3) gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results.
Residual: Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not
formalized; the formalization retains its partial-scope classification. Source: OpenAI, Local
smoothing for the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier
restriction for positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.

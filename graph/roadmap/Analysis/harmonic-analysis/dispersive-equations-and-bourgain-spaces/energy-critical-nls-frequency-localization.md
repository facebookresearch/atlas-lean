# Frequency localization at each time for a minimal-energy NLS blowup solution

**Lemma (Colliander et al., §4.2, Corollary 4.4).** At dyadic scale $L\in 2^{\mathbb Z}$, let $P_{\le L}$, $P_{<L}$, and $P_{\ge L}$ be the Fourier multipliers with symbols $\chi(\xi/L)$, $\chi(2\xi/L)$, and $1-\chi(2\xi/L)$, respectively, where $\chi$ is a fixed smooth cutoff equal to one for $|\xi|\le 1$ and supported in $|\xi|\le 2$. For dyadic $a<b$, set $P_{a<\cdot<b}=P_{<b}-P_{\le a}$, so that $P_{\le a}+P_{a<\cdot<b}+P_{\ge b}$ is the identity operator.

With this cutoff fixed, for each critical energy $E_{\mathrm{crit}}$ in the induction-on-energy setup there exists $\eta_*(E_{\mathrm{crit}})>0$ such that for any $0<\eta_5\le\eta_0\le\eta_*(E_{\mathrm{crit}})$ there exists a threshold $\eta_6^*(\eta_0,\eta_5,E_{\mathrm{crit}})>0$. Let $u$ be any minimal-energy blowup solution for the defocusing quintic NLS on $I_*\times\mathbb R^3$ with that critical energy and parameter $0<\eta_6\le\eta_6^*(\eta_0,\eta_5,E_{\mathrm{crit}})$.

There are dyadic factors $c(\eta),C(\eta)\in 2^{\mathbb Z}$ with $0<c(\eta)<1<C(\eta)<\infty$, depending only on $\eta$, $E_{\mathrm{crit}}$, and the fixed cutoff, such that for each $t\in I_*$ a single dyadic scale $N(t)\in 2^{\mathbb Z}$ satisfies, for every $\eta_5\le\eta\le\eta_0$,

$$
\lVert P_{\le c(\eta)N(t)}u(t)\rVert_{\dot H^1}\le\eta,\qquad
\lVert P_{\ge C(\eta)N(t)}u(t)\rVert_{\dot H^1}\le\eta,
$$

and

$$
\lVert P_{c(\eta)N(t)<\cdot<C(\eta)N(t)}u(t)\rVert_{\dot H^1}\asymp 1.
$$

The spatial norms are on $\mathbb R^3$, and $\asymp 1$ means bounded above and below by positive constants depending only on $E_{\mathrm{crit}}$. The same $N(t)$ works for all tolerances in the stated range.

## Depends on

- [Minimal-energy blowup solution for the 3D energy-critical NLS](energy-critical-nls-minimal-energy-blowup-solution.md)

## Proof depends on

- [Frequency delocalization implies a spacetime bound for the 3D energy-critical NLS](energy-critical-nls-frequency-delocalization-bound.md)

## Sources

- J. Colliander, M. Keel, G. Staffilani, H. Takaoka, and T. Tao, *Global well-posedness and scattering for the energy-critical nonlinear Schrödinger equation in $\mathbb R^3$*, Ann. of Math. 167(3) (2008), 767–865, [DOI: 10.4007/annals.2008.167.767](https://doi.org/10.4007/annals.2008.167.767), §1.2, pp. 775–776 (cutoffs), §4.1, p. 794 (parameter hierarchy), and §4.2, Corollary 4.4 and proof, equations (4.9)–(4.11), p. 798.

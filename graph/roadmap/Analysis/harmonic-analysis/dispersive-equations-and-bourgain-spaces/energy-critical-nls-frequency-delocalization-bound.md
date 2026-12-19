# Frequency delocalization implies a spacetime bound for the 3D energy-critical NLS

**Lemma (Colliander et al., §4.2, Proposition 4.3).** Fix the critical energy $E_{\mathrm{crit}}$ in the induction-on-energy setup. Write $P_{\le L}$ and $P_{\ge L}$ for the smooth Littlewood–Paley cutoffs at dyadic scale $L$: their Fourier symbols are $\chi(\xi/L)$ and $1-\chi(2\xi/L)$, where $\chi$ is a fixed smooth cutoff equal to one for $|\xi|\le 1$ and supported in $|\xi|\le 2$.

For every $\eta>0$ there exist a dyadic threshold $K_0(\eta,E_{\mathrm{crit}})\in 2^{\mathbb Z}$ and a constant $C(\eta,E_{\mathrm{crit}})>0$ depending only on $\eta$, $E_{\mathrm{crit}}$, and the fixed cutoff $\chi$. They are independent of $I_*$, $u$, $t_0$, $N_{\mathrm{lo}}$, and $\eta_6$. For any $N_{\mathrm{lo}},K\in 2^{\mathbb Z}$ with $K\ge K_0(\eta,E_{\mathrm{crit}})$, let $u$ be a minimal-energy blowup solution on $I_*$ with critical energy $E_{\mathrm{crit}}$ and arbitrary parameter $\eta_6>0$. If at some time $t_0\in I_*$,

$$
\lVert P_{\le N_{\mathrm{lo}}}u(t_0)\rVert_{\dot H^1(\mathbb R^3)}\ge\eta,\qquad
\lVert P_{\ge K N_{\mathrm{lo}}}u(t_0)\rVert_{\dot H^1(\mathbb R^3)}\ge\eta,
$$

then the entire interval obeys

$$
\lVert u\rVert_{L^{10}_{t,x}(I_*\times\mathbb R^3)}\le C(\eta,E_{\mathrm{crit}}).
$$

## Depends on

- [Minimal-energy blowup solution for the 3D energy-critical NLS](energy-critical-nls-minimal-energy-blowup-solution.md)

## Proof depends on

- [Long-time perturbation for the 3D energy-critical NLS](energy-critical-nls-long-time-perturbation.md)

## Sources

- J. Colliander, M. Keel, G. Staffilani, H. Takaoka, and T. Tao, *Global well-posedness and scattering for the energy-critical nonlinear Schrödinger equation in $\mathbb R^3$*, Ann. of Math. 167(3) (2008), 767–865, [DOI: 10.4007/annals.2008.167.767](https://doi.org/10.4007/annals.2008.167.767), §1.2, pp. 775–776 (cutoffs), and §4.2, Proposition 4.3, equations (4.6)–(4.8), p. 797.

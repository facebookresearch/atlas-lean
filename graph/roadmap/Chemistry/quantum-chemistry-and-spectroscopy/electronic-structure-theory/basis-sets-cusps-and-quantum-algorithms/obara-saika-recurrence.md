# Obara-Saika Vertical Recurrence Relation

Integrals over Cartesian Gaussians obey recurrences that raise angular momentum on one center by one unit using lower integrals and an auxiliary order $m$; starting from Boys-function $s$-type integrals they generate all overlap, kinetic, nuclear-attraction and electron-repulsion integrals exactly.

For a center $A\in\mathbb{R}^3$, exponent $\alpha>0$ and multi-index $\mathbf a\in\mathbb{N}^3$ let $\varphi_{\mathbf a}(r)=\prod_{i}(r_i-A_i)^{a_i}e^{-\alpha|r-A|^2}$, and similarly $\varphi_{\mathbf b},\varphi_{\mathbf c},\varphi_{\mathbf d}$ with $(B,\beta),(C,\gamma),(D,\delta)$. Put $\zeta=\alpha+\beta$, $\eta=\gamma+\delta$, $\rho=\zeta\eta/(\zeta+\eta)$, $P=(\alpha A+\beta B)/\zeta$, $Q=(\gamma C+\delta D)/\eta$, $W=(\zeta P+\eta Q)/(\zeta+\eta)$, $T=\rho|P-Q|^2$, $K_{AB}=e^{-\alpha\beta|A-B|^2/\zeta}$, $K_{CD}=e^{-\gamma\delta|C-D|^2/\eta}$, and let $\mathbf 1_i$ be the $i$-th unit multi-index. Define for $m\ge0$

$$
(\mathbf{ab}|\mathbf{cd})^{(m)}=\frac{2}{\sqrt\pi}\int_0^\infty\Bigl(\frac{s^2}{\rho+s^2}\Bigr)^m\int\int\varphi_{\mathbf a}\varphi_{\mathbf b}(r_1)\,e^{-s^2|r_1-r_2|^2}\,\varphi_{\mathbf c}\varphi_{\mathbf d}(r_2)\,dr_1\,dr_2\,ds ,
$$

so that $m=0$ gives the electron-repulsion integral. Then $(\mathbf{00}|\mathbf{00})^{(m)}=\frac{2\pi^{5/2}}{\zeta\eta\sqrt{\zeta+\eta}}K_{AB}K_{CD}F_m(T)$ with $F_m(T)=\int_0^1t^{2m}e^{-Tt^2}dt$, and

$$
\begin{aligned}
(\mathbf a{+}\mathbf 1_i\,\mathbf b|\mathbf{cd})^{(m)}&=(P_i-A_i)(\mathbf{ab}|\mathbf{cd})^{(m)}+(W_i-P_i)(\mathbf{ab}|\mathbf{cd})^{(m+1)}\\
&\quad+\frac{a_i}{2\zeta}\Bigl[(\mathbf a{-}\mathbf 1_i\,\mathbf b|\mathbf{cd})^{(m)}-\frac{\rho}{\zeta}(\mathbf a{-}\mathbf 1_i\,\mathbf b|\mathbf{cd})^{(m+1)}\Bigr]+\frac{b_i}{2\zeta}\Bigl[(\mathbf a\,\mathbf b{-}\mathbf 1_i|\mathbf{cd})^{(m)}-\frac{\rho}{\zeta}(\mathbf a\,\mathbf b{-}\mathbf 1_i|\mathbf{cd})^{(m+1)}\Bigr]\\
&\quad+\frac{c_i}{2(\zeta+\eta)}(\mathbf{ab}|\mathbf c{-}\mathbf 1_i\,\mathbf d)^{(m+1)}+\frac{d_i}{2(\zeta+\eta)}(\mathbf{ab}|\mathbf c\,\mathbf d{-}\mathbf 1_i)^{(m+1)},
\end{aligned}
$$

where terms with a negative index are omitted, together with the analogous relations raising $\mathbf b$, $\mathbf c$ or $\mathbf d$. For overlaps $S_{\mathbf{ab}}=\int\varphi_{\mathbf a}\varphi_{\mathbf b}$ one has $S_{\mathbf{00}}=(\pi/\zeta)^{3/2}K_{AB}$ and $S_{\mathbf a+\mathbf 1_i,\mathbf b}=(P_i-A_i)S_{\mathbf{ab}}+\frac{1}{2\zeta}(a_iS_{\mathbf a-\mathbf 1_i,\mathbf b}+b_iS_{\mathbf a,\mathbf b-\mathbf 1_i})$, and kinetic integrals are exact combinations of overlaps:

$$
\langle\varphi_{\mathbf a}|-\tfrac12\Delta|\varphi_{\mathbf b}\rangle=\sum_{i=1}^{3}\Bigl[\beta(2b_i+1)S_{\mathbf{ab}}-2\beta^2S_{\mathbf a,\mathbf b+2\mathbf 1_i}-\tfrac12b_i(b_i-1)S_{\mathbf a,\mathbf b-2\mathbf 1_i}\Bigr].
$$

Consequently every integral of these types is obtained by finitely many recurrence steps from $s$-type integrals, using only $F_m$ with $m\le|\mathbf a|+|\mathbf b|+|\mathbf c|+|\mathbf d|$.

## Context

These recurrences are the workhorse of modern integral engines in quantum chemistry. They make arbitrary angular momentum integrals over Gaussian basis functions exact and algorithmically cheap.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $1/r_{12}=\frac{2}{\sqrt\pi}\int_0^\infty e^{-s^2r_{12}^2}ds$; for fixed $s$ the integrand is Gaussian in $(r_1,r_2)$, and raising $a_i$ is the same as differentiating in $A_i$ plus multiplying by $1/(2\alpha)$-type terms. Using the identity $\partial_{A_i}\varphi_{\mathbf a}=2\alpha\varphi_{\mathbf a+\mathbf 1_i}-a_i\varphi_{\mathbf a-\mathbf 1_i}$ and translation invariance $\partial_A+\partial_B+\partial_C+\partial_D=0$, together with explicit derivatives of the $s$-type kernel with respect to centers, gives the recurrence; the substitution $t^2=s^2/(\rho+s^2)$ turns the $s$-integral into a Boys function and produces the factors $(W_i-P_i)$ and $\rho/\zeta$. The base case is a Gaussian integral computed by completing squares. Prerequisites are Gaussian integrals in six dimensions, the integral representation of $1/r$, differentiation under the integral sign with dominated convergence, and the Boys-function substitution.

## Sources

- S. Obara and A. Saika, Efficient recursive computation of molecular integrals over Cartesian Gaussian functions, J. Chem. Phys. 84 (1986) 3963-3974. [doi:10.1063/1.450106](https://doi.org/10.1063/1.450106)

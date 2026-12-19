# Head-Gordon-Pople Horizontal Recurrence Relation

Two-electron integrals satisfy $(\mathbf a,\mathbf b{+}\mathbf 1_i|\mathbf{cd})=(\mathbf a{+}\mathbf 1_i,\mathbf b|\mathbf{cd})+(A_i-B_i)(\mathbf{ab}|\mathbf{cd})$, moving angular momentum between centers of one electron without involving exponents, so a shell quartet follows from integrals with momentum on two centers.

Let $A,B\in\mathbb{R}^3$, and for a multi-index $\mathbf a\in\mathbb{N}^3$ and a contraction $\{(c_k,\alpha_k)\}_{k=1}^{K}$ with $\alpha_k>0$ independent of $\mathbf a$ put $\varphi_{\mathbf a}(r)=\prod_i(r_i-A_i)^{a_i}\sum_kc_ke^{-\alpha_k|r-A|^2}$; define $\varphi_{\mathbf b}$ on $B$ with a contraction independent of $\mathbf b$, and let $g$ be any function of electron 2 such that the integrals below converge absolutely (for instance a product of two such contracted functions on centers $C,D$). With $(\mathbf{ab}|g)=\int\int\varphi_{\mathbf a}(r_1)\varphi_{\mathbf b}(r_1)|r_1-r_2|^{-1}g(r_2)\,dr_1dr_2$, for each $i\in\{1,2,3\}$

$$
(\mathbf a,\mathbf b+\mathbf 1_i|g)=(\mathbf a+\mathbf 1_i,\mathbf b|g)+(A_i-B_i)(\mathbf{ab}|g).
$$

Consequently, for shells of total angular momenta $l_a,l_b,l_c,l_d$, every integral $(\mathbf{ab}|\mathbf{cd})$ with $|\mathbf a|=l_a$, $|\mathbf b|=l_b$, $|\mathbf c|=l_c$, $|\mathbf d|=l_d$ is an explicit polynomial in the components of $A-B$ and $C-D$ applied to the integrals $(\mathbf e\mathbf 0|\mathbf f\mathbf 0)$ with $l_a\le|\mathbf e|\le l_a+l_b$ and $l_c\le|\mathbf f|\le l_c+l_d$.

## Context

Because the relation is exponent-free, it can be applied after contraction, which greatly reduces the cost of integrals over contracted high-angular-momentum shells. It is used in essentially every modern Gaussian integral code together with a vertical recurrence.

## Depends on

None.

## Proof depends on

None.

## Expansion

The identity is pointwise in $r_1$: $(r_{1,i}-B_i)=(r_{1,i}-A_i)+(A_i-B_i)$, so $\varphi_{\mathbf a}\varphi_{\mathbf b+\mathbf 1_i}=\varphi_{\mathbf a+\mathbf 1_i}\varphi_{\mathbf b}+(A_i-B_i)\varphi_{\mathbf a}\varphi_{\mathbf b}$, because the polynomial prefactor on center $A$ is raised without touching the contraction; integrating against $|r_1-r_2|^{-1}g(r_2)$ gives the relation by linearity. The consequence follows by induction on $|\mathbf b|$ (then on $|\mathbf d|$ by the symmetric relation on the ket), each step lowering the angular momentum on $B$ by one while raising it on $A$. Prerequisites are absolute convergence of the Coulomb integrals for Gaussian-type products and a clean induction bookkeeping over multi-indices.

## Sources

- M. Head-Gordon and J. A. Pople, A method for two-electron Gaussian integral and integral derivative evaluation using recurrence relations, J. Chem. Phys. 89 (1988) 5777-5786. [doi:10.1063/1.455553](https://doi.org/10.1063/1.455553)

# Sharp scalar Lieb–Thirring bound on the line, as a statement

Fix $1/2<\gamma<3/2$ and let $W\geq0$ almost everywhere in real $L^{\gamma+1/2}(\mathbb R)$. Use the complex form domain $H^1(\mathbb R)$ of $L^2$ functions with distributional derivative in $L^2$, with pairing $\langle v,u\rangle=\int\overline v u$ and form $q_W(v,u)=\int\overline{v'}u'-\int W\overline v u$. A weak eigenvector $u$ at negative energy $-k^2$ has $k>0$ and $q_W(v,u)=-k^2\langle v,u\rangle$ for all $v\in H^1$. Let $M_\gamma(W)$ be the extended nonnegative supremum of $\sum_i k_i^{2\gamma}$ over all finite orthonormal families of such vectors (including the empty one). This is the statement that $M_\gamma(W)\leq C_\gamma\int W^{\gamma+1/2}$, where

$$
C_\gamma=2\left(\frac{\gamma-1/2}{\gamma+1/2}\right)^{\gamma-1/2}\frac{\Gamma(\gamma+1)}{2\sqrt\pi\,\Gamma(\gamma+3/2)}.
$$

The supremum of the ratio over admissible $W$ with positive potential integral is $C_\gamma$, both using $M_\gamma$ and restricting to single normalized eigenvectors. The admissible potential $(r+1)\operatorname{sech}^2(rx)$, $r=(\gamma-1/2)^{-1}$, has positive potential integral and achieves equality in the full bound. This is scalar and does not classify other equality cases.

Frank, Gontier and Lewin (2021) write that "The remaining part of the Lieb-Thirring conjecture, namely, the equality $L_{\kappa,1}=L^{(1)}_{\kappa,1}$ for all $1/2<\kappa<3/2$, has been confirmed by numerical experiments in [Lev14] but it is still open" (their Section 1.1.3; $L^{(1)}_{\kappa,1}$ is the one-bound-state constant). A proof has been claimed in an OpenAI preprint, "Sharp one-dimensional Lieb–Thirring constants" (23 September 2026).

## Expansion

- Add pages, each with its source (the challenge file and the OpenAI preprint cited below), for the definitions this statement uses and for the intermediate results of the preprint's proof.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.SharpLiebThirring.sharp_lieb_thirring` in the challenge file [lean/ComparatorChallenges/LiebThirring.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LiebThirring.lean#L81-L95), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LiebThirring.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/262.md)
- R. L. Frank, D. Gontier and M. Lewin, *The nonlinear Schrödinger equation for orthonormal functions II: application to Lieb–Thirring inequalities*, Comm. Math. Phys. 384 (2021), 1783–1828, <https://doi.org/10.1007/s00220-021-04039-5>: abstract and Section 1.1.3; read in [arXiv:2002.04964v3](https://arxiv.org/abs/2002.04964v3).
- OpenAI, *Sharp one-dimensional Lieb–Thirring constants* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Sharp-One-Dimensional-Lieb-Thirring-Constants-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.

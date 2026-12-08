# Word variables in a PCP tree countermodel take power values

Fix $(\Gamma_P,\varphi_P)$ and $\mathsf A$ as in §3. In a safe $A$-Kripke model for $A\in\mathsf A$ whose frame is a directed tree rooted at $u$, with $M\models\Gamma_P$ and $e(u,\varphi_P)<1$, put $a=e(u,z)$. For every world $v$, there exist $m_v,n_v\in\mathbb N$ with $e(v,x)=a^{m_v}$ and $e(v,y)=a^{n_v}$.

## Depends on

- [Three-variable modal encoding of a Post correspondence instance](pcp-modal-encoding.md)
- [Global consequence in many-valued Kripke models](global-consequence.md)
- [Classes with no uniform contraction bound](unbounded-noncontractivity.md)
- [Rooted tree frame](rooted-tree-frame.md)

## Proof depends on

- [The PCP parameter is constant on a rooted countermodel](constant-z.md)
- [The root of a PCP tree countermodel has finite height](finite-root-height.md)

## Expansion

In the induction on world height, a finite join is top in a chain only if one of its terms is top. Record that step and how (1) supplies the successor values for the disjunct selected by (3). This page only uses the power representation in Corollary 3.5.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §3, first assertion of Corollary 3.5 (p. 1588).

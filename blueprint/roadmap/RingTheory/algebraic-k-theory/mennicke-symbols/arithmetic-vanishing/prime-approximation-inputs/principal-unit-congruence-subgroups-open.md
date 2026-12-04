# Principal-unit congruence subgroups are open

For a non-archimedean local field $K$ of characteristic zero, let $\mathcal O_K$ have maximal ideal $\mathfrak p$ and normalized additive valuation $\operatorname{ord}$. For $s\ge1$, $U(s)=1+\mathfrak p^s=\{u\in K^\times:\operatorname{ord}(u-1)\ge s\}$ is an open subgroup of $\mathcal O_K^\times$, and hence of $K^\times$.

## Proof sketch

Choose a uniformizer $\pi$. The ideal $\mathfrak p^s$ is the closed valuation ball with multiplicative radius $v(\pi)^s\ne0$, so it is open. Translation by $1$ and restriction to $K^\times$ preserve openness. If $u=1+x$ with $x\in\mathfrak p^s$, then $u$ is an integral unit since $x$ is in the maximal ideal. Products satisfy $(1+x)(1+y)-1=x+y+xy\in\mathfrak p^s$, and $u^{-1}-1=-x/u\in\mathfrak p^s$. Thus this open set is the displayed subgroup.

## Depends on



## Proof depends on

- [A valued closed ball of nonzero radius is open](valued-closed-ball-is-open.md)
- [The local integral units are open](../../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/is-open-local-integral-unit-subgroup.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS33(1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Appendix before(A.1), printed p.81: U_P(s) is an open subgroup of U_P; the explicit valuation-ball/subgroup proof is given here.

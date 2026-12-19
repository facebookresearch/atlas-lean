# Enriched functor

Let $V$ be a monoidal category with locally small underlying category $V_0$ and unit
$I$. Let $A,B$ be [$V$-categories](../categories-enriched-in-a-monoidal-category/statement.md), with identities $j$ and
composition $m$ written in order of application. A **$V$-functor** $F:A\to B$ assigns
an object $Fx$ of $B$ to every object $x$ of $A$ and an arrow of $V_0$

$$
F_{xy}:A(x,y)\to B(Fx,Fy)
$$

for every pair $x,y$. For all objects $x,y,z$ it must satisfy

$$
\begin{aligned}
F_{xx}\circ j^A_x &= j^B_{Fx},\\
F_{xz}\circ m^A_{xyz} &= m^B_{Fx,Fy,Fz}\circ(F_{xy}\otimes F_{yz}).
\end{aligned}
$$

The first equation compares maps out of $I$; the second compares maps out of the
entire tensor $A(x,y)\otimes A(y,z)$.

## Sources

- Mathlib, [`CategoryTheory.EnrichedFunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean#L293-L303 "CategoryTheory.EnrichedFunctor").
- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §1.2, p. 9, (1.5)–(1.6),
  with the tensor arguments written in reverse order here.

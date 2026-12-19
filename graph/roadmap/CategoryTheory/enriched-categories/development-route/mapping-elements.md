# Elements of the mapping object are enriched natural transformations

Let $V$ be symmetric monoidal closed with unit $I$. Assume its underlying category
$V_0$ is locally small and admits all small limits. Let $A,B$ be $V$-categories and
$F,G:A\to B$ be $V$-functors for which the mapping object $[A,B]\,(F,G)$ exists.
Write $E_{x,FG}$ for its projection at $x$.

There is a bijection

$$
\begin{aligned}
V_0(I,[A,B]\,(F,G))&\longrightarrow
\operatorname{Nat}_V(F,G),\\
\alpha&\longmapsto (E_{x,FG}\circ\alpha)_{x\in A}.
\end{aligned}
$$

Here $\operatorname{Nat}_V(F,G)$ denotes $V$-natural transformations $F\Rightarrow G$:
families of maps $I\to B(Fx,Gx)$ satisfying the
[enriched naturality equation](naturality-comparison.md) on every hom-object
$A(x,y)$. No faithfulness of $V_0(I,-)$ is assumed.

## Depends on

- [Mapping object between enriched functors](mapping-object.md)
- [Unit-graded transformations](../enriched-natural-transformations-and-yoneda/enriched-natural-transformation/unit-graded-nat-trans.md)

## Proof depends on

- [Universal property of the enriched end](enriched-end.md)
- [Unit-graded naturality and the hom-object square](../enriched-natural-transformations-and-yoneda/enriched-natural-transformation/unit-graded-naturality-iff.md)
- [Covariant enriched representable](../enriched-natural-transformations-and-yoneda/representable/covariant-representable.md)
- [Contravariant enriched representable](../enriched-natural-transformations-and-yoneda/representable/contravariant-representable.md)

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §1.2, (1.7); §1.8(a),
  p. 19; §2.2, p. 29, (2.10)–(2.12).

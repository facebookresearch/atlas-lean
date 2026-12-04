# Multiplication of second coordinates preserves relative unimodularity

Let $A$ be a commutative ring with identity and $\mathfrak q$ an ideal. If $(a,b_1),(a,b_2)\in W_{\mathfrak q}(A)$, then

$$
(a,b_1b_2)\in W_{\mathfrak q}(A).
$$

## Proof sketch

Choose $x_i,y_i\in A$ with $ax_i+b_i y_i=1$. Set

$$
x=a x_1x_2+b_2x_1y_2+b_1y_1x_2,\qquad y=y_1y_2.
$$

Commutativity gives $ax+b_1b_2y=(ax_1+b_1y_1)(ax_2+b_2y_2)=1$. The condition $a-1\in\mathfrak q$ is unchanged, and $b_1b_2\in\mathfrak q$ because $\mathfrak q$ is an ideal.

## Depends on

- [Relative unimodular pairs](relative-unimodular-pairs.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for $SL_n$ ($n \ge 3$) and $Sp_{2n}$ ($n \ge 2$)*, Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [published original](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), §2, the definition of $W_{\mathfrak q}$, p.65, and the product-row domain in Definition2.5 (MS2), p.67; the displayed algebraic derivation verifies this domain.

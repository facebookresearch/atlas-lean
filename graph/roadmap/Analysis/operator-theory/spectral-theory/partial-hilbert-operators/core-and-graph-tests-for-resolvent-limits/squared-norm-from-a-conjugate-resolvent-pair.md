# Squared norm from a conjugate resolvent pair

**Lemma (Teschl, §6.6, proof of Lemma 6.37, p. 181).** Let $B$ be self-adjoint with domain $D(B)$ in a complex Hilbert space $H$ whose inner product is linear in the second argument. For nonreal $w$, write $R_B(w)=(B-wI)^{-1}$, where $I$ is the identity on $H$. If $z$ is nonreal and $\bar z$ is its complex conjugate, then for every $x\in H$,

$$
\|R_B(z)x\|^2
=\frac{\langle x,R_B(z)x\rangle-\langle x,R_B(\bar z)x\rangle}{z-\bar z}
=\frac{\operatorname{Im}\langle x,R_B(z)x\rangle}{\operatorname{Im}z}.
$$

**Proof.** For $u\in D(B)$ and nonreal $w$, the imaginary part of $\langle u,(B-wI)u\rangle$ is $-\operatorname{Im}w\,\|u\|^2$, since $\langle u,Bu\rangle$ is real. Cauchy–Schwarz gives $\|(B-wI)u\|\ge |\operatorname{Im}w|\,\|u\|$, so $B-wI$ is injective. To see that its range is closed, suppose $(B-wI)u_j\to y$. The estimate makes $(u_j)$ Cauchy, so $u_j\to u$ for some $u\in H$, and $Bu_j\to y+wu$. For every $v\in D(B)$, passing to the limit in $\langle Bv,u_j\rangle=\langle v,Bu_j\rangle$ gives $\langle Bv,u\rangle=\langle v,y+wu\rangle$. Thus $u\in D(B^*)=D(B)$ and $(B-wI)u=y$. If instead $v$ is orthogonal to the range, then $\langle Bu,v\rangle=\langle u,\bar w v\rangle$ for every $u\in D(B)$. Hence $v\in D(B^*)=D(B)$ and $Bv=\bar w v$. The estimate at $\bar w$ gives $v=0$. The range is therefore dense as well as closed, and the same estimate bounds the inverse on $H$.

For $a,b\in H$, set $u=R_B(z)a$ and $v=R_B(\bar z)b$. Both lie in $D(B)$, and symmetry gives $\langle u,b\rangle=\langle u,(B-\bar zI)v\rangle=\langle (B-zI)u,v\rangle=\langle a,v\rangle$. This proves $R_B(z)^*=R_B(\bar z)$. Also, applying $R_B(\bar z)$ to $(B-\bar z I)R_B(z)x=x+(z-\bar z)R_B(z)x$ gives $R_B(z)x-R_B(\bar z)x=(z-\bar z)R_B(\bar z)R_B(z)x$.

Take the inner product against $x$ in this last identity. The adjoint relation identifies $\langle x,R_B(\bar z)R_B(z)x\rangle$ with $\|R_B(z)x\|^2$ and $\langle x,R_B(\bar z)x\rangle$ with $\overline{\langle x,R_B(z)x\rangle}$. Dividing by $z-\bar z=2i\operatorname{Im}z$ gives both equalities.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=193), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.6, proof of Lemma 6.37, p. 181; §2.4, (2.72), p. 83, (2.84), p. 85, and Theorem 2.19, p. 86.

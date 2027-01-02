# Closedness of a full-domain resolvent product

**Lemma (Teschl, §6.1, proof of Lemma 6.2, p. 158).** Let $A$ and $B$ be linear operators on a separable complex Hilbert space $H$, with respective domains $D(A)$ and $D(B)$ satisfying $D(A)\subseteq D(B)$. Assume $A$ is closed and $B$ is closable, meaning that the closure of the graph of $B$ in $H\times H$ is the graph of a closed linear extension $\overline{B}$ of $B$. Let $z$ belong to the resolvent set $\rho(A)$, so that $A-zI:D(A)\to H$ is bijective with bounded inverse $R_A(z):H\to H$, where $I$ is the identity on $H$. Then $BR_A(z)$ is defined on all of $H$ and has closed graph in $H\times H$.

## Depends on

- [Closedness of a partial linear map](../../../spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof

The range of $R_A(z)$ is $D(A)$, so every resolvent value lies in $D(B)$. Suppose $x_n\to x$ and $BR_A(z)x_n\to y$ in $H$. The estimate $\|R_A(z)x_n-R_A(z)x\|\leq\|R_A(z)\|\,\|x_n-x\|$ gives $R_A(z)x_n\to R_A(z)x$. Each pair $(R_A(z)x_n,BR_A(z)x_n)$ lies in the graph of $B$, so its limit $(R_A(z)x,y)$ lies in the graph of $\overline{B}$. Since $R_A(z)x$ is already in $D(B)$ and $\overline{B}$ agrees with $B$ there, $y=BR_A(z)x$. This proves that the graph is closed without requiring $B$ itself to be closed.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=170), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.1, proof of Lemma 6.2, p. 158, closedness step for (ii) ⇒ (iii); §2.2, graph characterization of closability, p. 72; §2.4, (2.69)–(2.71), p. 83.

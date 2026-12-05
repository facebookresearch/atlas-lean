# The orientation sign in a regular-graded transfer

Let $G=C_{2^n}$ with $n\ge1$, $\gamma$ a generator, and let $C_2$ be the $G$-set given by the unique quotient $G\twoheadrightarrow C_2$. For a $G$-spectrum $X$ and virtual real $G$-representation $V$ of virtual dimension $d$, let $\epsilon\in\{1,-1\}$ be the degree of $\gamma$ on the underlying sphere $i_e^*S^V$. Then the image of the collapse followed by restriction,

$$
\pi_V^G(X\wedge C_{2+})\longrightarrow\pi_V^G X\longrightarrow\pi_d(X|_e),
$$

is contained in the image of $1+\epsilon\gamma$ on $\pi_d(X|_e)$, where $\gamma$ acts on the underlying $X$. For $V=c\rho_G$ with odd $c$, one has $\epsilon=-1$, so the containing image is that of $1-\gamma$.

## Proof sketch

Nonequivariantly the source before the collapse splits into two summands, and $\gamma$ sends $(a,b)$ to $(\epsilon\gamma b,\epsilon\gamma a)$. Restricted classes are invariant, hence have the form $(a,\epsilon\gamma a)$, and collapse adds the two coordinates. The generator acts on the real regular representation by an even-length cycle of basis vectors, so its determinant is $-1$.

## Depends on

- [RO(G)-graded equivariant homotopy groups](../finite-group-foundations/group-spaces-and-cells/ro-g-graded-homotopy.md)
- [Stable transfers for subgroup inclusions](../change-of-groups-and-mackey-functors/finite-group-stable-transfer.md)

## Proof depends on

- [Representation suspension is invertible](../finite-group-foundations/group-spaces-and-cells/representation-suspension-invertibility.md)

## Sources

- M. A. Hill, M. J. Hopkins, D. C. Ravenel, On the nonexistence of elements of Kervaire invariant one, Annals of Mathematics 184 (2016), 1–262 — [source edition](https://annals.math.princeton.edu/wp-content/uploads/annals-v184-n1-p01-p.pdf), Lemma 7.20 and proof, pp. 102–103.

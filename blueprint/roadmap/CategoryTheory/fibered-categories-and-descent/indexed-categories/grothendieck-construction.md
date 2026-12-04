# Grothendieck construction of an indexed category

For an $\mathcal S$-indexed category $\mathcal C$, its **Grothendieck construction**
$\int\mathcal C$ has objects $(A,X)$ with $A\in\mathcal S$ and $X\in\mathcal C_A$.
A morphism $(A,X)\to(B,Y)$ is a pair $(f,u)$ with $f:A\to B$ and
$u:X\to f^*Y$ in $\mathcal C_A$.

If the indexing's unit and composition isomorphisms are $u_A$ and $\alpha_{f,g}$, the
identity at $(A,X)$ is $(1_A,u_{A,X})$ and composition is

$$
(g,v)\circ(f,u)=
\bigl(gf,\ \alpha_{f,g,Z}\circ f^*(v)\circ u\bigr).
$$

The projection $\pi:\int\mathcal C\to\mathcal S$ sends $(A,X)$ to $A$ and $(f,u)$ to
$f$. Its canonical cartesian lift of $f:A\to B$ at $(B,Y)$ is
$(f,1):(A,f^*Y)\to(B,Y)$; an arrow $(f,u)$ is cartesian precisely when $u$ is an
isomorphism. Thus the construction includes the displayed cleavage of the projection.

## Depends on

- [Indexed category](indexed-category.md)

## Proof depends on

## Sources

- B. Jacobs, *Categorical Logic and Type Theory*, North-Holland, 1999,
  Definition 1.10.1 and Proposition 1.10.2(i), pp. 107–108, with the cartesian-lifting
  universal property of §1.1. [Book](https://www.cs.ru.nl/B.Jacobs/CLT/bookinfo.html).

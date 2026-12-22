# Minimisation of a coercive convex functional

Suppose $F:H\to\mathbb R$ is coercive, convex and lower semicontinuous for the norm on a Hilbert space $H$. There are $m\in\mathbb R$ and $u\in H$ such that $F(u)=m$ and $m\le F(v)$ for every $v\in H$.

## Depends on

- [Coercive functional on a Hilbert space](coercive-functional.md)
- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Convex and strictly convex functions](convex-and-strictly-convex-functions.md)
- [Norm lower semicontinuity and weak sequential lower semicontinuity](sequential-lower-semicontinuity.md)

## Proof depends on

- [Minimisation on a norm-closed bounded convex set](minimum-on-a-norm-closed-bounded-convex-set.md)

## Expansion

Attach the closedness, boundedness and convexity of a closed Hilbert ball used when applying Theorem 8.49 in Hunter and Nachtergaele, proof of Theorem 8.50, p. 211.

- Prove that if $F:H\to\mathbb R$ is coercive, there is $R>0$ such that $F(x)>F(0)$ for every $x\in H$ with $\|x\|>R$ (stated without proof in Hunter and Nachtergaele, 2001, §8.6, proof of Theorem 8.50, p. 211).
- Prove that if, in addition, $F$ is convex and lower semicontinuous for the norm, then the restriction of $F$ to the closed ball $\{x:\|x\|\le R\}$ attains its minimum ([Minimisation on a norm-closed bounded convex set](minimum-on-a-norm-closed-bounded-convex-set.md)).
- Prove that this minimum on the closed ball is the minimum of $F$ on $H$ (stated without proof in Hunter and Nachtergaele, 2001, §8.6, proof of Theorem 8.50, p. 211).

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), [§8.6, definition of coercivity and Theorem 8.50, p. 211](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=25).

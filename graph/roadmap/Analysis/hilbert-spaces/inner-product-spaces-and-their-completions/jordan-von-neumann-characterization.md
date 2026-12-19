# Jordan–von Neumann characterization of inner-product norms

A norm $N$ on a complex vector space $V$ is induced by an inner product if and only if it satisfies the parallelogram law. In other words, a complex inner product $B$ with $B(x,x)=N(x)^2$ for every $x\in V$ exists exactly when

$$
N(x+y)^2+N(x-y)^2=2N(x)^2+2N(y)^2\qquad(x,y\in V).
$$

## Depends on

- [Positive-definite real or complex inner product](complex-inner-product-and-its-induced-norm.md)
- [Parallelogram law for a norm](parallelogram-law-for-a-complex-norm.md)
- [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [Polarization identity for a real or complex inner product](complex-polarization-of-the-norm.md)

## Expansion

- Prove that, for a norm $N$ satisfying the parallelogram law, the function $s(x,y)=\tfrac14\bigl(N(x+y)^2-N(x-y)^2+i\,N(x-iy)^2-i\,N(x+iy)^2\bigr)$ on $V\times V$ satisfies $s(x,x)=N(x)^2$ and $s(x,y)=\overline{s(y,x)}$ for all $x,y\in V$ (stated without proof in Teschl, 2014, §0.3, proof of Theorem 0.23).
- Prove that $s(x,y)+s(x,z)=2\,s\bigl(x,\tfrac{y+z}{2}\bigr)$ for all $x,y,z\in V$ (stated without proof in Teschl, 2014, §0.3, proof of Theorem 0.23).
- Prove that $s(x,y)+s(x,z)=s(x,y+z)$ for all $x,y,z\in V$ (Teschl, 2014, §0.3, proof of Theorem 0.23).
- Prove that $s(x,\alpha y)=\alpha\,s(x,y)$ for all $x,y\in V$ and every positive dyadic rational $\alpha=m/2^n$ (Teschl, 2014, §0.3, proof of Theorem 0.23).
- Prove that $\alpha\mapsto s(x,\alpha y)$ is continuous on $(0,\infty)$ for all $x,y\in V$ (stated without proof in Teschl, 2014, §0.3, proof of Theorem 0.23).
- Prove that $s(x,-y)=-s(x,y)$ and $s(x,iy)=i\,s(x,y)$ for all $x,y\in V$ (stated without proof in Teschl, 2014, §0.3, proof of Theorem 0.23).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=35), 2nd ed., AMS Graduate Studies in Mathematics 157, §0.3, p. 23, Theorem 0.23 (Jordan–von Neumann), (0.47)–(0.48) and proof.

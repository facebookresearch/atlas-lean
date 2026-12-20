# The homogeneous Hasse coefficient of a smooth plane cubic

Let $p\ge5$ be prime and let $C=V(F)\subset\mathbb P^2_{\overline{\mathbb F}_p}$ be a smooth cubic given by a homogeneous cubic $F(w,x,y)$. With any point chosen as the elliptic-curve origin, $C$ is supersingular if and only if

$$
[(wxy)^{p-1}]F(w,x,y)^{p-1}=0.
$$

The scalar is taken for the chosen equation and coordinates; its vanishing is intrinsic.

## Proof sketch

Use $0\to\mathcal O_{\mathbb P^2}(-3)\xrightarrow{F}\mathcal O_{\mathbb P^2}\to\mathcal O_C\to0$. The connecting map identifies $H^1(C,\mathcal O_C)$ with the one-dimensional $H^2(\mathbb P^2,\mathcal O(-3))$. On the latter, the Frobenius on $H^1(C,\mathcal O_C)$ is represented by raising a Čech class to the $p$th power and then multiplying by $F^{p-1}$; indeed $F\cdot F^{p-1}=F^p$ on the left of the sequence. In the standard three-chart cover the degree-$-3$ generator is $1/(wxy)$. In $F^{p-1}/(wxy)^p$ only the term with all three exponents negative survives in Čech degree two, so only the coefficient displayed contributes. This is the single-equation case of Kudo and Harashita's Proposition B.2.2. By their §1, Frobenius on $H^1(C,\mathcal O_C)$ vanishes precisely when the Jacobian of $C$ is superspecial. The smooth cubic has genus one, so its chosen origin identifies it with its Jacobian. In dimension one, superspecial means that this elliptic curve is supersingular.

## Depends on

- [Projective Space](../../../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/projective-space.md)
- [Supersingular elliptic curves](../is-supersingular.md)

## Proof depends on

- [Stacks Project, Tag 03SM](../../../../schemes-and-morphisms/frobenius-and-perfection/frobenius-geometry/absolute-frobenius.md)

## Sources

- Keenan Monks, *On supersingular elliptic curves and hypergeometric functions*, Involve **5** (2012), no. 1, 99–113, [published article](https://msp.org/involve/2012/5-1/involve-v5-n1-p11-p.pdf), Definition 2.1 and Lemma 2.2, pp. 102–103.
- Momonari Kudo and Shushi Harashita, *Superspecial curves of genus 4 in small characteristic*, Finite Fields and Their Applications **45** (2017), 131–169, [published article](https://doi.org/10.1016/j.ffa.2016.12.001), [authors' text](https://arxiv.org/pdf/1607.01114v2), §1 and Proposition B.2.2: the Frobenius characterization of superspecial curves and the coefficient formula for complete intersections, here specialized to one cubic in $\mathbb P^2$.

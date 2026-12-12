# A first-order equation for the primitive

Fix a continuous real function $g$ on $[0,1]$. Solving $f+Vf=g$ for $f\in C([0,1],\mathbb R)$ is equivalent to solving

$$
F'(x)+F(x)=g(x),\qquad F(0)=0
$$

for $F\in C^1([0,1],\mathbb R)$, using one-sided derivatives at the endpoints. The correspondence sends $f$ to its primitive $F=Vf$ and sends $F$ back to $f=F'$.

## Expansion

Statement prerequisites:

- [The Volterra operator](../volterra-operator.md)
- [The domain of the Volterra operator](../volterra-space.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

Proof prerequisites:

- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [The clamped extension is continuous](../volterra-extend-continuous.md)
- [The clamped extension agrees with the original function on the unit interval](../volterra-extend-apply-of-mem.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=15), World Scientific, §5.3, Example 5.29, p. 104, reduction of the equation for the identity plus (5.11) to the initial value problem.

# Cosine inputs preclude a lower norm bound

For each integer $n\ge1$, put $f_n(x)=\cos(n\pi x)$ on $[0,1]$. For the Volterra operator $V$ on real continuous functions with the supremum norm,

$$
\|f_n\|_\infty=1,\qquad (Vf_n)(x)=\frac{\sin(n\pi x)}{n\pi},\qquad \|Vf_n\|_\infty\longrightarrow 0.
$$

Consequently no $c>0$ satisfies $\|Vf\|_\infty\ge c\|f\|_\infty$ for every continuous $f$.

## Depends on

- [The Volterra operator](../volterra-operator.md)
- [The domain of the Volterra operator](../volterra-space.md)

## Proof depends on

- [Evaluation formula for the Volterra operator](../volterra-operator-apply.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

Attach the sine antiderivative and uniform trigonometric bounds used to evaluate and bound the images of the cosines in Example 5.31, p. 105.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=16), World Scientific, §5.3, Example 5.31, p. 105; definition of the integration operator in Example 5.28, p. 104, (5.11).

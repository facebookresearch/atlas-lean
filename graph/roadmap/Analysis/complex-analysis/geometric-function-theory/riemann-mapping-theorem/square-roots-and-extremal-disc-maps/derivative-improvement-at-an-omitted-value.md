# An omitted disc value gives a strict improvement of the base-point derivative

Let $U$ be a plane domain with the global square-root property and choose $p\in U$. Let $f:U\to\mathbb D$ be holomorphic and injective, with $f(p)=0$. If $q\in\mathbb D\setminus f(U)$, there is another holomorphic injection $h:U\to\mathbb D$ with $h(p)=0$ and

$$|f'(p)|=\frac{2\sqrt{|q|}}{1+|q|}\,|h'(p)|<|h'(p)|.$$

Indeed $q\ne0$ since $0=f(p)$. The comparison is between maps normalized at the same point, not a derivative bound for arbitrary disc-valued functions.

## Depends on

- [The global holomorphic square-root property of a plane domain](global-square-root-property.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Open unit disc](../unit-disk.md)

## Proof depends on

- [Automorphisms of the open unit disc](../../unit-disc-automorphisms.md): write $\varphi_q(w)=(w-q)/(1-\bar q w)$ and take a holomorphic square root $g$ of $\varphi_q\circ f$; then $h=\varphi_{g(p)}\circ g$. Both maps remain injective, and $|g|<1$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): differentiate $g^2=\varphi_q\circ f$ and $g=\varphi_{-g(p)}\circ h$ at $p$. Using $g(p)^2=-q$ gives the displayed factor; $2\sqrt{|q|}<1+|q|$ because $|q|<1$.
- [An injective holomorphic map has nonvanishing derivative](../../injective-holomorphic-maps/deriv-ne-zero-of-inj-on.md): the derivative of the new injection is nonzero, making the improvement strict.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §6.3, proof of Theorem 6.3.1, p. 157 (choice of an omitted value, square root, recentering and derivative identity); Remark 6.3.4, p. 158. The factor and strict improvement are displayed on p. 157; the scalar inequality making the factor less than one is left there as a calculus exercise.

# Phase coupling of two limit-circle endpoints

On $I=(a,b)$ let $\tau f=r^{-1}(-(pf')'+qf)$, with $1/p,q,r$ real and locally integrable and $1/p,r>0$ almost everywhere. Let $D_{\max}$ consist of the functions in $L^2(I,r\,dx)$ with $f,pf'$ locally absolutely continuous and $\tau f\in L^2(I,r\,dx)$. Assume both endpoints are limit circle: all solutions of $\tau u=0$ are square integrable with respect to $r\,dx$ near each endpoint.

At each end $e$ choose real solutions $u_{e,1},u_{e,2}$ of $\tau u=0$ normalized by $W(u_{e,1},u_{e,2})=1$, where $W_x(u,v)=u(x)(pv')(x)-(pu')(x)v(x)$. Use the interior one-sided limits to set

$$\Gamma_e f=\bigl(W_e(u_{e,1},f),\ W_e(u_{e,2},f)\bigr).$$

For every real $\theta$, one self-adjoint realization of $\tau$ acts on the domain

$$\{f\in D_{\max}:\ \Gamma_a f=e^{i\theta}\Gamma_b f\}.$$

This identifies the two boundary vectors rather than imposing a separate scalar condition at each end. It gives a family of extensions, not a classification of all extensions. At regular ends with bases normalized to the same ordinary value and quasi-derivative coordinates, phase one gives periodic value and quasi-derivative data.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the measure for both the maximal domain and the limit-circle test is $r(x)\,dx$.
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): require absolute continuity of each indicated representative on every compact subinterval.
- [Wronskian](../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md): in the two-function determinant use the quasi-derivative in the derivative column, with no complex conjugation in the definition of $W$.
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): self-adjointness of the realization: its adjoint has the same domain and the same action.

## Proof depends on

- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the domain of the adjoint must equal the proposed domain; cancellation of the endpoint form alone proves only symmetry.

## Expansion

Attach the endpoint Green identity (9.7), p. 218, the dense compactly supported realization and its maximal adjoint (Lemma 9.4, (9.11) and (9.13), pp. 220–221), and the joint surjectivity of the two endpoint trace pairs, obtained by localizing the normalized solutions as on p. 221 using the interior interpolation posed as an exercise in Problem 9.1, p. 222.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=236), AMS Graduate Studies in Mathematics 157 (2014), §9.2, (9.22) and the coupled extension (9.26) with its periodic specialization, p. 224, contrasted with the separated realization of Theorem 9.6, p. 223. The differential expression, measure, maximal domain and Wronskian conventions are (9.1)–(9.7), pp. 217–218; the square-integrability characterization is Theorem 9.9, p. 227.

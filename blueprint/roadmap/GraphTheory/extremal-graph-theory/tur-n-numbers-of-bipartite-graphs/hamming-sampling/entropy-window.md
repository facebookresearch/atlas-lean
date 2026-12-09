# The entropy window for Hamming sampling

Let $h$ be binary entropy in bits. Set $\tau=(\sqrt{3}-1)/2$ and $\kappa=3/2-(3/4)\log_2 3$. The endpoints $L=\kappa+\tau\log_2 3$ and $U=2h(\tau)-1$ satisfy

$$
U-L=W,\qquad W=\frac14\log_2\!\left(\frac{97+56\sqrt{3}}{192}\right)>0.
$$

The midpoint $\beta=(L+U)/2$ lies strictly between $L$ and $U$, with $0<\beta<1$. Write $s=W/8$ for the entropy slack. The exponent $\gamma=3/2+s/(1-\beta)$ is strictly greater than $3/2$.

## Proof sketch

The identity $2h(\tau)-\tau\log_2 3=2\log_2(1+1/\sqrt{3})$ reduces the difference of the endpoints to the displayed logarithm. Its argument exceeds one. Since $1-\beta>0$, the same positive width gives a positive exponent gain.

## Sources

- [Binary entropy in bits, radius fraction and width](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L9384-L9394)
- [Positivity of the certificate](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L11358-L11368)
- [Entropy identity at the radius fraction](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L11409-L11418)
- [Endpoints, exact width and midpoint inequalities](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L11457-L11503)
- [Midpoint bounds, slack and positive exponent gain](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L11524-L11560)
- [Extremal exponent](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18125-L18131)

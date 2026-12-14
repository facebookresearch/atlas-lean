# Change of variables for image measures

Let $\alpha$ and $\beta$ be measurable spaces, let $\mu$ be a measure on $\alpha$, and let $\varphi \colon \alpha \to \beta$
be almost everywhere measurable for $\mu$, that is, equal $\mu$-almost everywhere to a measurable map. The image
measure $\varphi_*\mu$ on $\beta$ gives each measurable set $B \subseteq \beta$ the mass $\mu(\varphi^{-1}(B))$. Let $G$ be
a real normed vector space and let $f \colon \beta \to G$ be almost everywhere strongly measurable for $\varphi_*\mu$,
that is, equal $\varphi_*\mu$-almost everywhere to a pointwise limit of measurable functions with finitely many
values. Then

$$\int_\beta f(y) \, (\varphi_*\mu)(dy) = \int_\alpha f(\varphi(x)) \, \mu(dx).$$

Both integrals are [Bochner integrals](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md), with the conventions that the integral of a function that is not integrable is
$0$, and that every integral is $0$ when $G$ is not complete.

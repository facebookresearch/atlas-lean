# Integrating an indicator cutoff over a set

Let $\mu$ be a measure on a measurable space $X$, let $S\subseteq X$ be any set and let $A\subseteq X$ be measurable. For any real normed vector space $E$ and function $f:X\to E$, write $\mathbf 1_A f$ for the function equal to $f$ on $A$ and zero elsewhere. Then

$$
\int_S \mathbf 1_A f\,d\mu=\int_{S\cap A} f\,d\mu.
$$

Each integral is a Bochner integral for the corresponding restricted measure, taken as zero if the integrand is not integrable or if $E$ is not complete.

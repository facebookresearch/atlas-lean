# A first-order approximation for shrinking set integrals

Let $X$ be a topological measurable space with measurable open sets, $μ$ a locally finite measure on $X$, and $f:X→E$ a function into a real Banach space. At $x∈X$, assume $f$ is continuous and there is a neighbourhood $U$ of $x$ such that $f$ is almost everywhere strongly measurable for the restriction of $μ$ to $U$. Let $L$ be a filter on an index set $I$. Suppose the sets $S_i⊆X$ eventually lie inside each neighbourhood of $x$ along $L$, and the real numbers $m_i$ eventually equal $μ.\mathrm{real}(S_i)$, the measure of $S_i$ converted to a real number (with infinite mass converted to zero). Write $e_i=∫_{S_i}f\,dμ-m_i⋅f(x)$, where the dot is real scalar multiplication. Then $e=o_L(m)$: for every real $ε>0$, eventually $‖e_i‖≤ε|m_i|$ along $L$. The Bochner integral is zero for a nonintegrable integrand.

## Idea

Subtracting the constant function with value $f(x)$ isolates the local oscillation. Continuity makes this oscillation small throughout shrinking sets; the set measure supplies the scale.

## Statements

- [The local integral is its volume times the point value up to little o](the-local-integral-is-its-volume-times-the-point.md) (`ContinuousAt.integral_sub_linear_isLittleO_ae`)

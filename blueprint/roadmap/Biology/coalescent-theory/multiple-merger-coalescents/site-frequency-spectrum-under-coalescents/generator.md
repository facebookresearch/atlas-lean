# Generator

The **generator of the Λ-Fleming–Viot process**, for a finite measure `Λ`, with mutation
parameter `θ` and mutation matrix `M`, applied to a polynomial `p` in the type frequencies and
evaluated at `x` (Koskela, Jenkins and Spanò 2018, equation (1)):

`𝒢 p(x) = Λ{0} / 2 · ∑ᵢⱼ xᵢ (δᵢⱼ - xⱼ) ∂ᵢ∂ⱼ p(x) + θ / 2 · ∑ᵢⱼ xⱼ (Mⱼᵢ - δᵢⱼ) ∂ᵢ p(x)
  + ∫_{(0,1]} ∑ᵢ xᵢ (p((1 - r) x + r eᵢ) - p(x)) / r² Λ(dr)`,

where `eᵢ` is the `i`-th unit vector. The first term is the Wright–Fisher diffusion of the
Kingman part `Λ{0}`, the second the mutation drift, and the third the multiple-merger
reproduction events, in which a fraction `r` of the population is replaced by the offspring
of one individual, of type `i` with probability `xᵢ`. In this time unit a pair of lineages
coalesces at rate `Λ [0, 1]`, and mutations fall on each lineage at rate `θ / 2`, the library
convention (`Domains/Biology/README.md`); the source's mutation rate `θ` is this `θ / 2`. The
source writes `∑ᵢ` outside the integral; the sum is taken inside, where the integrand is
integrable for `x` in the simplex and every finite `Λ` (`integrableOn_jump`).

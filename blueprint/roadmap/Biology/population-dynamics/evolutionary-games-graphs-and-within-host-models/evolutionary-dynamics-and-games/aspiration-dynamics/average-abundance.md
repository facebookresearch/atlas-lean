# Average abundance of strategy `A` in aspiration dynamics

For weights `κ s` on the
strategy profiles `s : Fin N → Bool`, the sum `∑ s, κ s * (#{i | s i} / N)`, where `#{i | s i}`
is the number of individuals playing `A` (`s i = true`), with the convention `x / 0 = 0`. For a
stationary distribution `κ` of the dynamics it is the source's average abundance
`⟨x_A⟩ = ∑_s κ_s (∑_i s_i) / N`, with `s_i = 1` for `A` and `s_i = 0` for `B`.

## Sources

- B. Wu and L. Zhou, PLoS Comput. Biol. 14(9) (2018), e1006035, Models section.

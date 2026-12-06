# Bit size of a rational

An integer `r` has its integer bit size; a non-integer `r = p / q`
in lowest terms with `q ≥ 1` has `‖r‖ = 1 + ⌈log₂(|p| + 1)⌉ + ⌈log₂(q + 1)⌉`. Lean's `Rat.num`
and `Rat.den` are the reduced numerator and positive denominator. See Ben-Amram and Genaim, §2.1,
and Schrijver, §2.1.

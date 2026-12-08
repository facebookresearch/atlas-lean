# Command

Commands over stores `V → α`: `skip`, the assignment `x := e` of a total expression
`e : (V → α) → α`, sequencing `c₁; c₂`, the conditional `if b then c₁ else c₂` and the loop
`while b do body`, with Boolean guards `b : (V → α) → Bool`.

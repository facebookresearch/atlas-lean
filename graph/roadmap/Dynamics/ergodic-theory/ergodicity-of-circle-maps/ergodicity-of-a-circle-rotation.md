# Ergodicity of a circle rotation

Let $p>0$ be real and equip the circle $C=\mathbb R/p\mathbb Z$ with Haar measure of total mass $p$. For $a\in C$, the rotation $R_a(x)=a+x$ is ergodic for this measure if and only if $a$ has infinite additive order: $na\ne 0$ in $C$ for every positive integer $n$.

Here ergodicity means that $R_a$ is measurable, preserves the measure, and every set that agrees almost everywhere with a measurable set and with its own preimage under $R_a$ is null or has null complement.

## Sources

- Mathlib, [`AddCircle.ergodic_add_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/AddCircleAdd.lean#L29 "AddCircle.ergodic_add_left").

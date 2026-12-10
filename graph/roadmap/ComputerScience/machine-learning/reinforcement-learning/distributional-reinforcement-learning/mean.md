# Mean

The mean at state $s$ and action $a$ is the Bochner integral $\int x\,\eta(s,a)(dx)$. It is the
expectation when the identity is integrable under that component law. Otherwise Mathlib's Bochner
integral returns $0$ at that component, not a finite expectation.

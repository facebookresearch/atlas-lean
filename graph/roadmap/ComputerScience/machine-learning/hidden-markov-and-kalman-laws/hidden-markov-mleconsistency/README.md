# Consistency of maximum likelihood for finite hidden Markov models

The data are symbols recorded at successive discrete times; the hidden state at each time is not observed. A [family](hmmfamily.md) first specifies weights and [regularity](regular.md) gives them their stationary probability interpretation. An [observation law](is-obs-law.md) describes all finite symbol words. A [maximum likelihood estimator](is-mle.md) instead selects a parameter from the one word observed so far.

The two consistency results differ in their conclusions: the estimate can approach the [equivalence class](tendsto-inf-dist-equiv-class.md) without approaching one named parameter. [Convergence to the true parameter](tendsto-mle-of-identifiable.md) additionally requires that no other admissible parameter has its observation law.

- [Finite hidden Markov model family](hmmfamily.md)
- [Regularity of a finite hidden Markov model family](regular.md)
- [Evaluating a finite hidden Markov model family](to-hmm.md)
- [Observation law of a finite hidden Markov model](is-obs-law.md)
- [Observational equivalence of two parameters](equiv.md)
- [Log-likelihood](log-lik.md)
- [Maximum likelihood estimator](is-mle.md)
- [Consistency up to equivalence](tendsto-inf-dist-equiv-class.md)
- [Strong consistency under identifiability](tendsto-mle-of-identifiable.md)

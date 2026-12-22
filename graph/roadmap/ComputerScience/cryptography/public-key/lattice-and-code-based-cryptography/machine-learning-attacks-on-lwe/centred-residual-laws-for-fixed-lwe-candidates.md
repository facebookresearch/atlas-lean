# Centred residual laws for fixed LWE candidates

What is the joint law of the centred residuals when the candidate is fixed before the verification samples are drawn?

Fix integers $n\ge 1$, $q\ge 2$ and $N\ge 2$, a secret $s\in\mathbb Z_q^n$ and a candidate $s'\in\mathbb Z_q^n$. Take $N$ fresh LWE pairs $(a_i,b_i)$ with secret $s$, independent uniform rows $a_i$ and independent errors $e_i$ of common law $\chi_e$ on $\mathbb Z_q$, independent of the rows. For $1\le i\le N$, write $r_i$ for the representative of the residual $R_i=b_i-a_i\cdot s'$ in $(-q/2,q/2]$. Let $\sigma_{\mathrm{emp}}$ denote the sample standard deviation of the $r_i$.

## Expansion

- Relate $R_i$ to $a_i\cdot(s-s')+e_i$ modulo $q$ without any randomness assumption.
- For $s'=s$, determine whether the $r_i$ are independent draws from the centred image of $\chi_e$.
- If some coordinate of $s-s'$ is a unit modulo $q$, establish surjectivity of $a\mapsto a\cdot(s-s')$ and determine whether the $r_i$ are independent uniform draws from the $q$ integers in $(-q/2,q/2]$.
- Determine the variance of the centred uniform law and compare the two cases when $\chi_e$ itself is uniform.
- For a supplied threshold $\theta>0$, analyse the rule that accepts when $\sigma_{\mathrm{emp}}\le\theta$, distinguishing fresh samples from reused or reduced ones.

## Depends on

- [LWE with a prescribed secret distribution](../small-and-sparse-secret-lwe/lwe-with-a-secret-distribution.md)
- [Residual spread for an LWE secret candidate](lwe-candidate-residual-spread.md)
- [Reduced LWE pairs from lattice reduction of the sample matrix](reduced-lwe-samples.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Uniform distribution on a finite type](../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Uniform images under surjective homomorphisms of finite abelian groups](uniform-image-under-surjective-homomorphism.md)
- [An independent shift of a uniform group element](independent-shift-of-a-uniform-group-element.md)

## Sources

- Emily Wenger, Mingjie Chen, François Charton and Kristin Lauter, [*SALSA: Attacking Lattice Cryptography with Transformers*](https://proceedings.neurips.cc/paper_files/paper/2022/file/e28b3369186459f57c94a9ec9137fac9-Paper-Conference.pdf), NeurIPS 2022, proceedings PDF, §4.4, p. 5; [arXiv:2207.04785v2](https://arxiv.org/pdf/2207.04785v2), §4.4, p. 6 (comparison with the error spread and approximate uniformity).
- Cathy Li, Jana Sotáková, Emily Wenger, Mohamed Malhou, Evrard Garcelon, François Charton and Kristin Lauter, *Salsa Picante: a machine learning attack on LWE with binary secrets*, [arXiv:2303.04178v3](https://arxiv.org/pdf/2303.04178v3), 2023, §2.1, p. 2 (sample notation), §4.3, p. 7 and Appendix A.2, p. 15 (verification on the original samples and confidence intervals, not an exact joint law for fresh samples). [ACM CCS 2023 edition](https://doi.org/10.1145/3576915.3623076) (not read; unverified).

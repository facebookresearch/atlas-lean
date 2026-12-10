# Local test identities

For finite proof positions and alphabet, and finite nonempty
seed and query spaces, a test passes on a seed exactly when its decision rule accepts the
indexed proof answers. Its uniform acceptance probability is the fraction of accepting seeds.
The query trace has `|Q|` entries, counting repeated positions. The Shannon entropy of the
uniform seed is `log₂ |R|` bits. The acceptance probability of `blrLocalTest` equals the BLR
acceptance probability `BooleanCube.blrAcceptProb` of the proof with Boolean outputs converted
by `BooleanCube.cubeVal`.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009; I. Dinur, "The PCP Theorem by Gap Amplification", *Journal of the ACM* 54(3), 2007.

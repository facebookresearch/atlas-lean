# Generating polynomial for the number of failed XOR checks

Take $m$ parity checks on $n$ independent uniform signs, each with a prescribed sign.
Checks may repeat and empty scopes are allowed. For a real $z$, the mean of $z^e$, where
$e$ is the number of failed checks, equals the following sum. Keep just the check subsets
$D$ in which every variable occurs evenly. Each contributes its product of required signs
times $((1-z)/2)^{|D|}((1+z)/2)^{\max\{m-|D|,0\}}$. At $z=0$ this gives the exact
probability that the assignment satisfies every equation, including inconsistent systems.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, §1.3, pp. 24–25, gives parity orthogonality; Definition 7.26 and Example 7.32, pp. 186–188, describe satisfaction values and ternary XOR constraints. The generating-polynomial identity for arbitrary scopes, repeated checks and empty scopes is proved here.

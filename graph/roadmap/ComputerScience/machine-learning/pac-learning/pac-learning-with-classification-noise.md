# Efficient PAC learning under random classification noise

For each positive integer $n$, let $X_n$ be a nonempty measurable space of inputs of length $n$, and let $\mathcal C_n$ be a class of measurable functions from $X_n$ to $\{0,1\}$. Fix a representation scheme $\mathcal R$ for measurable Boolean concepts on these spaces that can represent every target in $\mathcal C_n$. Each representation has a nonnegative integer size; write $s(f)$ for the least size of a representation of $f$.

The family $(\mathcal C_n)$ is efficiently PAC learnable under random classification noise using $\mathcal R$ if a single learner and a polynomial $p$ give the following guarantee. For every $n$, target $f\in\mathcal C_n$, probability distribution $\mathcal D$ on $X_n$, noise rate and upper bound $0\le\eta\le\bar\eta<1/2$, and accuracy and failure parameters $0<\varepsilon,\delta\le 1$, give the learner $\bar\eta,\varepsilon,\delta,n,s(f)$ and access to an example oracle. On each call, the oracle independently draws $x\sim\mathcal D$ and a bit $B$ with $\Pr[B=1]=\eta$, using fresh draws independent of all earlier calls. It returns $(x,f(x))$ if $B=0$ and $(x,1-f(x))$ if $B=1$.

The learner halts within time $p(1/(1-2\bar\eta),1/\varepsilon,1/\delta,n,s(f))$ and outputs a representation in $\mathcal R$ of a hypothesis $h:X_n\to\{0,1\}$. With probability at least $1-\delta$ over the oracle draws and the learner's randomness, its clean error $\Pr_{x\sim\mathcal D}[h(x)\ne f(x)]$ is at most $\varepsilon$. When no representation scheme is specified, there must be such a scheme in which hypotheses on length-$n$ inputs can be evaluated in time polynomial in $n$.

## Depends on

- [Efficient PAC learning of representation classes](computational-complexity-of-learning/efficient-pac-learning-of-representation-classes.md)

## Proof depends on

None.

## Sources

- M. Kearns, "Efficient Noise-Tolerant Learning from Statistical Queries", Journal of the ACM 45(6) (November 1998), 983–1006, Section 2, p. 986 (representation size); Section 3, pp. 986–987, Definition 2; Section 4, p. 989 (hypothesis evaluation convention). https://homepages.math.uic.edu/~lreyzin/papers/kearns98.pdf

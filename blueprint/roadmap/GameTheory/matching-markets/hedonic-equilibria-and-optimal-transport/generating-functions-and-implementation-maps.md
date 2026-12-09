# Generating functions and implementation maps

Let $X$ and $Y$ be compact subsets of metric spaces, and let $\varphi : X \times Y \times \mathbb R \to \mathbb R$ be a *generating function*: continuous, strictly decreasing in its third argument, and with $\varphi(x, y, \mathbb R) = \mathbb R$ for all $(x, y) \in X \times Y$. In the matching reading, $X$ and $Y$ are the types of buyers and sellers, and $\varphi(x, y, v)$ is the most utility buyer type $x$ can get when matched with seller type $y$ while providing $y$ with utility $v$. In the principal-agent reading, $X$ is the set of agent types, $Y$ the set of decisions, and $\varphi(x, y, v)$ the utility of type $x$ from decision $y$ when it pays the transfer $v$. The quasilinear case $\varphi(x, y, v) = f(x, y) - v$, with $f$ continuous, is one example.

For all $x, y$ and $u \in \mathbb R$ there is exactly one $v$ with $u = \varphi(x, y, v)$; write it $\psi(y, x, u)$. So the *inverse generating function* $\psi : Y \times X \times \mathbb R \to \mathbb R$ satisfies

$$u = \varphi\big(x, y, \psi(y, x, u)\big), \qquad v = \psi\big(y, x, \varphi(x, y, v)\big),$$

and $\psi$ is strictly decreasing in its third argument.

Let $B(X)$ and $B(Y)$ be the bounded real functions on $X$ and on $Y$, the *profiles*, ordered pointwise. The *implementation maps* send $v \in B(Y)$ and $u \in B(X)$ to

$$\Phi v(x) = \sup_{y \in Y} \varphi\big(x, y, v(y)\big), \qquad \Psi u(y) = \sup_{x \in X} \psi\big(y, x, u(x)\big),$$

with values in the extended real line. A profile $v$ *implements* $(u, \mathbf y)$, for $u \in B(X)$ and an assignment $\mathbf y : X \to Y$, if every $x$ satisfies

$$u(x) = \max_{y \in Y} \varphi\big(x, y, v(y)\big) = \varphi\big(x, \mathbf y(x), v(\mathbf y(x))\big),$$

and $u$ implements $(v, \mathbf x)$, for $\mathbf x : Y \to X$, if every $y$ satisfies

$$v(y) = \max_{x \in X} \psi\big(y, x, u(x)\big) = \psi\big(y, \mathbf x(y), u(\mathbf x(y))\big).$$

 In the matching reading, $v$ implements $(u, \mathbf y)$ when every buyer type $x$ finds it best to match with $\mathbf y(x)$ and gets $u(x)$ by doing so, given that sellers must receive $v$.

The source shows that $\Phi v$ and $\Psi u$ are bounded, so that the implementation maps go from $B(Y)$ to $B(X)$ and from $B(X)$ to $B(Y)$; the pages here do not use this.

## Depends on

None beyond the real numbers and compact metric spaces.

## Proof depends on

None: a definition has no proof.

## Sources

- Georg Nöldeke and Larry Samuelson, "The implementation duality", Econometrica 86 (2018), 1283–1324, Sections 2.1–2.3 (Assumption 1, the inverse generating function (1)–(2), profiles and implementability (3)–(6)) and Section 3.1 (the implementation maps (8)–(9)); read in the published article. <https://doi.org/10.3982/ECTA13307>

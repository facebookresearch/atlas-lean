# The constructible hierarchy is Σ₁-definable

There is a $\Sigma_1$ formula $\varphi(\alpha, y)$ of the language of set theory that defines the
constructible hierarchy in ZF: ZF proves that for every ordinal $\alpha$ and every $y$, $y = L_\alpha$
if and only if $\varphi(\alpha, y)$. One such formula says that $\alpha$ is an ordinal and there is a
function $h$ with domain $\alpha + 1$ such that $h(\alpha) = y$ and, for all $\gamma < \beta \le \alpha$,
$\mathrm{Def}(h(\gamma)) \subseteq h(\beta)$ and every element of $h(\beta)$ lies in
$\mathrm{Def}(h(\gamma'))$ for some $\gamma' < \beta$; the relation $Y = \mathrm{Def}(X)$ is itself
$\Sigma_1$.

## Depends on

- [The constructible hierarchy and the constructible universe L](constructible-hierarchy.md)
- [Σ₁ formulas are upward absolute for transitive classes](../transitive-models-and-absoluteness/sigma-one-upward-absoluteness.md)

## Proof depends on

- [Codes of formulas and internal satisfaction](../transitive-models-and-absoluteness/codes-of-formulas-and-satisfaction.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Facts 2.23–2.28 ($\Sigma_1$
  definitions of $\mathrm{Form}$, truth values and $\mathrm{Def}$) and Fact 2.29,
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.

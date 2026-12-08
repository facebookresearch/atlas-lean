# Survival probability of switching strategies in the iterated survival game

**Model.** Two individuals play $n$ steps. In each step both choose $C$ or $D$ and each survives the step independently with probability given by its own behaviour and its partner's: $a$ for $C$ against $C$, $b$ for $C$ against $D$, $c$ for $D$ against $C$, $d$ for $D$ against $D$; an individual whose partner has died survives each remaining step with the loner probability $a_0$, and a dead individual stays dead. All five parameters lie in $[0,1]$ and are fixed over the game. For $0 \le i \le n$, strategy $S_i$ plays $C$ for the first $n-i$ steps and $D$ for the last $i$ steps ($S_0$ is all-$C$, $S_n$ all-$D$). The payoff $A(S_j; S_i)$ is the probability that an individual playing $S_j$ against a partner playing $S_i$ is alive after step $n$.

**Theorem.** Write $G_m(x,y) = \sum_{k=0}^{m-1} x^k y^{m-1-k}$ for the finite geometric sum, which is defined for all $x, y$ and equals $\frac{x^m - y^m}{x - y}$ when $x \ne y$. Let $i, j \le n$. For $j \ge i$,

$$\begin{aligned}
A(S_j;S_i) ={}& a^{2(n-j)}(bc)^{j-i}d^{2i}
+ a(1-a)\,a_0^{\,j}\,G_{n-j}(a_0, a^2) \\
&+ c(1-b)\,a^{2(n-j)}a_0^{\,i}\,G_{j-i}(a_0, bc)
+ d(1-d)\,a^{2(n-j)}(bc)^{j-i}\,G_{i}(a_0, d^2),
\end{aligned}$$

and for $j \le i$ the same formula holds with $b$ and $c$ exchanged and $i$ and $j$ exchanged. Against a fully cooperative partner, if $a > 0$, $a_0 \ne a^2$ and $a_0 \ne bc$,

$$A(S_j;S_0) = \frac{a-a^2}{a_0-a^2}\,a_0^{\,n} + a^{2n}\left[\frac{a_0-c}{a_0-bc}\Big(\frac{bc}{a^2}\Big)^{j} + \Big(\frac{c-bc}{a_0-bc}-\frac{a-a^2}{a_0-a^2}\Big)\Big(\frac{a_0}{a^2}\Big)^{j}\right],$$

and, for all parameter values, $A(S_j;S_0)$ does not depend on $d$.

## Remarks

The source's version assumes more: "We assume that $a>d$, so individuals in *CC* pairs fare better than individuals in *DD* pairs", and "All five payoff values are strictly between 0 and 1" (Sect. 1, with Table 1). It writes the three sums in (12) as $\frac{a_0^{\,n-j}-a^{2(n-j)}}{a_0-a^2}$, $\frac{a_0^{\,j-i}-(bc)^{j-i}}{a_0-bc}$ and $\frac{a_0^{\,i}-d^{2i}}{a_0-d^2}$, and (13) symmetrically, quotients that "represent sums of geometric series which are well-defined for all payoff values" (Sect. 2, after Eq. (11)).

The source prints the formula against $S_0$, its Eq. (14), without the conditions $a_0 \ne a^2$ and $a_0 \ne bc$, although it divides by $a_0 - a^2$ and by $a_0 - bc$ (Sect. 3). It treats $a_0 = a^2$ separately, where "we cannot use the results for geometric series", with its Eq. (21) (Sect. 3.2). The formula also needs $a_0 \ne bc$, a case the source never treats; the Expansion gives the value there. That remark concerns quotients that are geometric sums, as in (12) and (13), and not those of Eq. (14).

## Proof sketch

Track one individual through the states (alive with partner, alive alone, dead). For a pair of behaviours $XY$ the one-step transition matrix is upper triangular with diagonal entries equal to the pair survival probability ($a^2$, $bc$ or $d^2$), $a_0$ and $1$; these are its eigenvalues, and diagonalizing gives closed-form matrix powers, for example the first row of $A_{CC}^k$ is $\big(a^{2k},\ a(1-a)\frac{a_0^k - a^{2k}}{a_0-a^2},\ \cdot\big)$. For $j \ge i$ the game is the product $A_{CC}^{\,n-j}A_{DC}^{\,j-i}A_{DD}^{\,i}$, and $A(S_j;S_i)$ is the sum of the first two entries of its first row. The four terms are the four disjoint ways to survive: the partner also survives the whole game, or the partner dies during the $CC$, the mixed, or the $DD$ phase, after which the individual survives alone at rate $a_0$. In the mixed phase the individual (playing $D$) survives with probability $c$ while its cooperating partner dies with probability $1-b$, giving the factor $c(1-b)$. Setting $i = 0$ removes the $DD$ phase and yields the formula against $S_0$; note that $n$ and $j$ separate, so the optimal $j$ against $S_0$ is independent of $n$ once $n$ is large enough.

## Expansion

Derived here, not stated in the source: without its conditions the formula against $S_0$ is undefined, while the formula for $j \ge i$ at $i = 0$ gives $A(S_j;S_0)$ for all parameter values:

$$A(S_j;S_0) = a^{2(n-j)}(bc)^{j} + a(1-a)\,a_0^{\,j}\sum_{k=0}^{n-j-1}a_0^{\,k}a^{2(n-j-1-k)} + c(1-b)\,a^{2(n-j)}\sum_{k=0}^{j-1}a_0^{\,k}(bc)^{j-1-k}.$$

For example, with $n = 2$, $j = 0$, $a = 1/2$ and $a_0 = a^2 = 1/4$, the individual survives both steps with probability $A(S_0;S_0) = a^3 + a(1-a)\,a_0 = 3/16$, while the formula against $S_0$ divides by $a_0 - a^2 = 0$. At $a_0 = a^2$ the geometric-sum form is the source's Eq. (21), $A(S_j;S_0) = a^{2n}\big[\frac{a^2-c}{a^2-bc}\big(\frac{bc}{a^2}\big)^{j} + (n-j)\frac{1-a}{a} + \frac{c-bc}{a^2-bc}\big]$ when $a^2 \ne bc$.

## Sources

- O. Salagnac and J. Wakeley, "The consequences of switching strategies in a two-player iterated survival game", Journal of Mathematical Biology 82 (2021), Sect. 1 (Table 1 and the assumptions on the payoffs), Sect. 2 "Markov model of individual survival and preliminary calculations", Eqs. (6)–(13), Sect. 3 "Playing with a fully cooperative partner", Eq. (14), and Sect. 3.2, Eq. (21), <https://doi.org/10.1007/s00285-021-01569-3>, PMCID PMC7867574.

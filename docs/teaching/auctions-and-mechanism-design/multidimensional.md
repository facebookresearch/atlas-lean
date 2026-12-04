# Multidimensional mechanisms

[Course home](README.md) · Previous: [Revenue](revenue.md) · Next: [Frontier](frontier.md)

With more than one number of private information per agent, monotonicity of an allocation is no longer enough. Lesson 12 replaces it by cyclic monotonicity and constructs payments as potentials on a graph of types. Lesson 14 shows how revenue maximization changes with two goods: lotteries can earn strictly more than any deterministic menu, and the size of a menu controls what it can earn.

## Lesson 12. Cyclic monotonicity and payments

**Objectives.** Prove Rochet's theorem in the generality of Ashlagi, Braverman, Hassidim and Monderer: a randomized allocation rule on an **arbitrary** set of types is implementable with payments exactly when it is cyclically monotone. Construct the payments from anchored path lengths without assuming that a shortest path exists.

**Builds on.** Lessons 1, 3 and 4, with [`IsDominantStrategyIncentiveCompatible`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/is-dominant-strategy-incentive-compatibl.md) and [`revelationPrinciple_dominantStrategy`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/revelation-principle-dominant-strategy.md). Reading: Ashlagi, Braverman, Hassidim and Monderer (2010) §2, equations (1)–(3) and Theorem 1; Rochet (1987); AGT Proposition 9.27 and Definition 9.28.

**Model.** One agent (or one agent with the others' reports fixed). A finite set $A$ of alternatives; a set $D\subseteq\mathbb{R}^A$ of types, with no finiteness, convexity or finite-image assumption; an allocation rule $f:D\to\Delta(A)$ giving a lottery over alternatives; utility $v\cdot f(w)-p(w)$ for type $v$ reporting $w$, which is risk-neutral and quasilinear. The rule is *implementable* if some $p:D\to\mathbb{R}$ makes truthful reporting optimal for every type.

**The type graph.** Put an edge from $w$ to $v$ with length
$$\ell(w\to v)=v\cdot\big(f(v)-f(w)\big),$$
what type $v$ gains from its own lottery over $w$'s. Incentive compatibility from $v$ against $w$ reads $p(v)\le p(w)+\ell(w\to v)$: payments are a *potential* for these lengths. $f$ is *cyclically monotone* if every finite cycle $v^0,v^1,\dots,v^k=v^0$ in $D$ has $\sum_{j=0}^{k-1}\ell(v^j\to v^{j+1})\ge0$. Repeated nodes are allowed.

**Theorem 12.1** (Rochet; Ashlagi–Braverman–Hassidim–Monderer). *$f$ is implementable if and only if it is cyclically monotone.*

*Necessity.* Add the incentive inequalities $p(v^{j+1})\le p(v^j)+\ell(v^j\to v^{j+1})$ around the cycle: the payments telescope to $0\le\sum_j\ell(v^j\to v^{j+1})$.

*Sufficiency.* If $D$ is empty there is nothing to prove. Otherwise fix an anchor $v^0\in D$ and set
$$p(v)=\inf\Big\{\sum_{j=0}^{k-1}\ell(v^j\to v^{j+1}) : v^0,v^1,\dots,v^k=v \text{ a finite path in } D\Big\}.$$
- *Finite.* Any path from $v^0$ to $v$ followed by the edge $v\to v^0$ is a cycle, so its length is at least $-\ell(v\to v^0)$. The infimum is bounded below by the return edge, hence finite. The empty path shows $p(v^0)\le0$, and the same bound gives $p(v^0)\ge0$.
- *Potential.* Appending the edge $w\to v$ to any path ending at $w$ gives a path ending at $v$, so $p(v)\le(\text{length of the path to }w)+\ell(w\to v)$ for every such path; taking the infimum over paths to $w$ gives $p(v)\le p(w)+\ell(w\to v)$.

No step needs a shortest path to exist. On an infinite domain the infimum need not be attained (Exercise 12.2).

**Bridge to several deterministic agents.** Fix agent $i$ and the others' reports $v_{-i}$, let $D=V_i$, and let $f(w)$ be the point mass on the outcome $g(w,v_{-i})$. Then $v\cdot f(w)=v(g(w,v_{-i}))$, so every step length, and hence every cycle sum, is the one the library's deterministic condition sums for agent $i$ at that profile of the others. Theorem 12.1 then gives prices $p_i(\cdot\,;v_{-i})$ for each $i$ and each $v_{-i}$; together they form a dominant-strategy incentive-compatible payment rule, because the constraints of agent $i$ compare its reports only with $v_{-i}$ fixed.

**What the library states.** [`SocialChoiceMonotonicity.IsCyclicallyMonotone`](../../../blueprint/roadmap/GameTheory/mechanism-design/dsic-characterizations/is-cyclically-monotone.md) is the deterministic specialization: several agents, the other reports fixed, outcomes in $A$ rather than lotteries, and the value of a deterministic outcome in place of the inner product $v\cdot f(w)$. Its two-step cycles give weak monotonicity, [`SocialChoiceMonotonicity.IsCyclicallyMonotone.isWeaklyMonotone`](../../../blueprint/roadmap/GameTheory/mechanism-design/dsic-characterizations/is-weakly-monotone-2.md) and [`SocialChoiceMonotonicity.IsWeaklyMonotone`](../../../blueprint/roadmap/GameTheory/mechanism-design/dsic-characterizations/is-weakly-monotone.md). The taxation principle [`Taxation.taxationPrinciple_iff`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/TaxationPrinciple.lean#L100) says the same implementability in menu form: with the others' reports fixed, each agent faces a price for each outcome and gets a utility-maximizing outcome among those its reports can reach ([`Taxation.HasTaxationMenus`](../../../blueprint/roadmap/GameTheory/mechanism-design/the-taxation-principle/has-taxation-menus.md)). Reports with equal outcomes pay equally ([`Taxation.payment_eq_of_outcome_eq`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/TaxationPrinciple.lean#L87)). Theorem 12.1 with lotteries and arbitrary type sets and the potential construction are proved above, not cited, and so is the bridge below.

**A worked lottery rule.** Two alternatives, types $v_t=(0,t)$ for $t=0,1,2$, and $f$ giving the second alternative with probability $0,\tfrac12,1$. Anchored at $t=0$, the path lengths give $p=(0,\tfrac12,\tfrac32)$: to type $1$ the direct edge has length $\tfrac12$ and the detour through type $2$ has length $2-\tfrac12$; to type $2$ the detour through type $1$, $\tfrac12+1=\tfrac32$, beats the direct edge, $2$. Type $2$ is then indifferent between its lottery and type $1$'s.

**Boundary cases.** (i) *Pairwise is not enough.* Three types over three outcomes, where each type values its own outcome at $1$, the preceding outcome at $2$ and the following at $0$, and the rule gives each type its own outcome: every two-type comparison holds with equality, but the cycle $0\to1\to2\to0$ has total length $-3$, so no payments exist. (ii) *Empty and singleton domains:* trivially implementable. (iii) *Repeated nodes:* a cycle may revisit a type; the definition and the potential construction allow it.

**Formal anchors.** [`Taxation.isIncentiveCompatible_iff_hasTaxationMenus`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/TaxationPrinciple.lean#L128). Statement pages [Weak monotonicity and cyclic monotonicity of social choice rules](../../../blueprint/roadmap/GameTheory/mechanism-design/dsic-characterizations/weak-monotonicity-and-cyclic-monotonicity-of-social-choice-rules.md), [Implementable rules are weakly monotone; cyclic monotonicity characterizes implementability](../../../blueprint/roadmap/GameTheory/mechanism-design/dsic-characterizations/implementable-rules-are-weakly-monotone-cyclic-monotonicity-characterizes-implem.md) and [Taxation principle](../../../blueprint/roadmap/GameTheory/mechanism-design/dsic-characterizations/taxation-principle.md).

**Exercises.** [12.1 Summing around a cycle](problem-sets.md#exercise-121-summing-deviations-around-a-cycle), [12.2 Prices from path lengths](problem-sets.md#exercise-122-prices-from-anchored-path-lengths), [12.3 Pairwise but not cyclic](problem-sets.md#exercise-123-boundary-pairwise-monotone-but-not-cyclically-monotone).

## Lesson 14. Revenue with two goods

**Objectives.** For one additive buyer and two independent goods, compute a lottery menu that earns strictly more than **every** deterministic mechanism, not merely more than selling the goods separately; bound what menus of a given size can earn; see that separate sale and bundling can swap rank.

**Builds on.** Lessons 7 and 12, with [`Taxation.taxationPrinciple_iff`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/TaxationPrinciple.lean#L100) and [`SocialChoiceMonotonicity.IsCyclicallyMonotone`](../../../blueprint/roadmap/GameTheory/mechanism-design/dsic-characterizations/is-cyclically-monotone.md). Reading: Hart and Reny (2015) §3.2, Example 4, Table 6 and Proposition 12 (pp. 912–913; the paper also proves that this mechanism is the unique optimum, which the course does not use); Hart and Nisan (2019) §3.3, Proposition 3.1(i) and (iii) (arXiv v3 numbering).

**Model.** One buyer with values $x=(x_1,x_2)\ge0$ for two goods, additive: a lottery $g=(g_1,g_2)\in[0,1]^2$ of receiving each good is worth $g\cdot x$. A mechanism is a menu of (lottery, price) entries plus the free opt-out; the buyer picks a utility-maximizing entry, and ties are broken in the seller's favor. By the taxation principle, every incentive-compatible, individually rational direct mechanism is such a menu.

**The example.** Values are i.i.d. with $\Pr[1]=\tfrac16$, $\Pr[2]=\tfrac12$, $\Pr[4]=\tfrac13$. The menu
$$\big\{\ (\tfrac12,0)\text{ at }1,\quad(0,\tfrac12)\text{ at }1,\quad(1,1)\text{ at }4\ \big\}$$
earns $\tfrac{61}{18}$: the types $(1,2)$ and $(2,1)$, of total mass $\tfrac16$, buy a half-chance of their better good for $1$, the six types with $x_1+x_2\ge4$ (total mass $\tfrac{29}{36}$) buy the bundle for $4$, and $(1,1)$ buys nothing. Seller-favorable tie-breaking matters: five of the nine types are indifferent. $(1,2)$ and $(2,1)$ are indifferent between buying and opting out, $(1,4)$ and $(4,1)$ between the bundle and a half-chance at their better good, and $(2,2)$ among all four options. Exercise 14.1 lists all nine types and checks every incentive constraint.

**No deterministic menu earns as much.** A deterministic menu prices the bundles $\{1\}$, $\{2\}$ and $\{1,2\}$. For a fixed assignment of bundles to types, the best prices solve a linear program whose constraints all have the form $p_S-p_T\le x(S)-x(T)$ or $p_S\le x(S)$ with integer right sides. Such a constraint matrix is totally unimodular, so an optimum is attained at **integer** prices. No bundle is worth more than $8$ to any type, so a price above $8$ simply removes that entry. Enumerating $p_{\{1\}},p_{\{2\}},p_{\{1,2\}}\in\{0,1,\dots,16\}$ with seller-favorable choices, the best deterministic revenue is $\tfrac{10}3=\tfrac{60}{18}<\tfrac{61}{18}$, attained by selling each good separately at $2$. The bundle alone earns $\tfrac{29}9$. The randomized optimum over all menus is $\tfrac{61}{18}$; the dual certificate in the solution of Exercise 14.1 proves the upper bound.

**Theorem 14.1** (Hart–Nisan, Proposition 3.1(i), (iii)). *For a buyer with nonnegative additive values for $k\ge2$ goods, whose values may be correlated, let $\mathrm{Rev}[m]$ be the optimal revenue from menus with at most $m$ entries, not counting the free opt-out, and $\mathrm{BRev}$ the revenue from selling the grand bundle at its best price. Then $\mathrm{Rev}[1]=\mathrm{BRev}$ and $\mathrm{Rev}[m]\le m\cdot\mathrm{BRev}$.*

*Proof.* A buyer who takes entry $(g,t)$ has $g\cdot x\ge t$ (it beats opting out), and $g\cdot x\le x_1+\dots+x_k$ because $g\le1$ and $x\ge0$. So entry $(g,t)$ is chosen with probability at most $\Pr[\sum_jx_j\ge t]$, and it contributes at most $t\Pr[\sum_jx_j\ge t]\le\mathrm{BRev}$ when $t\ge0$ (and at most $0$ when $t<0$). One entry gives $\mathrm{Rev}[1]\le\mathrm{BRev}$, and the bundle at its best price shows equality; $m$ entries give at most $m\,\mathrm{BRev}$.

**Separate sale versus bundling.** Two independent fair goods with values in $\{1,2\}$: separate sale earns $2$ and the bundle $\tfrac94$. With values in $\{0,1\}$: separate sale earns $1$ and the bundle $\tfrac34$. Neither format dominates.

**Formal anchors.** [`Taxation.HasTaxationMenus`](../../../blueprint/roadmap/GameTheory/mechanism-design/the-taxation-principle/has-taxation-menus.md). Statement page [Menu-size complexity of revenue approximation](../../../blueprint/roadmap/GameTheory/mechanism-design/menu-size-complexity-of-revenue-approximation.md).

**Exercises.** [14.1 The nine types](problem-sets.md#exercise-141-the-nine-types-of-the-lottery-example), [14.2 Menu size one](problem-sets.md#exercise-142-one-menu-entry-earns-at-most-the-bundle), [14.3 Separate versus bundle](problem-sets.md#exercise-143-boundary-separate-sale-and-bundling-swap-rank).

[Course home](README.md) · Previous: [Revenue](revenue.md) · Next: [Frontier](frontier.md)

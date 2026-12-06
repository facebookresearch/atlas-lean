# Graduate combinatorial auctions: graded exercises and worked solutions

Companion to the [course guide](combinatorial-auctions-graduate.md). Each week has three problems of increasing difficulty: **(a)** a computation (10 points), **(b)** a proof (15 points) and **(c)** a boundary problem (15 points), in which a hypothesis is dropped or a tempting argument is tested and the conclusion must be shown to fail. Notation and conventions are those of the guide: $p(S)=\sum_{j\in S}p_j$, $D(v,p)$ is the set of all surplus-maximizing bundles, allocations are pairwise disjoint and need not cover the goods, and $S+j$ abbreviates $S\cup\{j\}$.

In numerical examples, a bundle not covered by a listed value or valuation rule is worth zero unless stated otherwise. This does not restrict valuations in the general proofs.

**Grading.** A computation earns full credit only with the full table or enumeration that justifies it, not just the final number. A proof earns full credit only if it names the hypothesis used at each step where one is needed (normalization, free disposal, nonnegative prices, disjointness, finiteness). A boundary problem earns full credit only if the counterexample is checked against *every* hypothesis it is claimed to satisfy. Citing a roadmap page or a course label is not a proof; citing a Lean declaration is a proof only if the declaration is in the Atlas library and its hypotheses match the claim.

## Week 1. Bundles and free disposal

**1.1 (a).** Goods $a,b,c$ cover the sets $\{1,2\}$, $\{2,3\}$ and $\{3\}$, and $v(S)$ is the number of elements covered by $S$. Tabulate $v$, check that it is normalized and monotone, and compute the marginal value of $c$ at $\emptyset$ and at $\{b\}$.

*Solution.* $v(\emptyset)=0$, $v(a)=2$, $v(b)=2$, $v(c)=1$, $v(ab)=3$, $v(ac)=3$, $v(bc)=2$, $v(abc)=3$. It is normalized, and monotone because a larger bundle covers a superset of elements. The marginal value of $c$ is $v(c)-v(\emptyset)=1$ at $\emptyset$ and $v(bc)-v(b)=0$ at $\{b\}$, since $b$ already covers element $3$.

**1.2 (b).** Let $v$ be normalized and monotone. Prove that $0\le v(S)$ for every $S$ and that $v(S\cup T)\ge\max(v(S),v(T))$. Prove that with no bidders the welfare of the unique allocation is $0$.

*Solution.* $\emptyset\subseteq S$, so monotonicity gives $v(\emptyset)\le v(S)$, and normalization gives $v(\emptyset)=0$. Since $S\subseteq S\cup T$ and $T\subseteq S\cup T$, monotonicity gives both lower bounds. With no bidders an allocation is the empty function, there is exactly one, and its welfare is the empty sum $0$. *Grading:* 5 points for each part; the first part must cite both hypotheses.

**1.3 (c).** (i) Give a normalized valuation with a negative value, and a monotone valuation with a negative value. (ii) With no goods, describe all normalized valuations and all monotone valuations.

*Solution.* (i) On one good, $v(\emptyset)=0$, $v(\{a\})=-1$ is normalized and not monotone. The constant $-1$ is monotone and not normalized. Each fails $0\le v(S)$, so each hypothesis is needed. (ii) The only bundle is $\emptyset$. A normalized valuation is the zero function. Every valuation is monotone, including $v(\emptyset)=-7$; monotonicity alone says nothing about the sign of $v(\emptyset)$.

## Week 2. Price-taking, demand and queries

**2.1 (a).** One good, $v(\emptyset)=0$ and $v(\{a\})=2$. Compute $D(v,p)$ for $p\in\{1,2,3\}$.

*Solution.* The surpluses are $0$ for $\emptyset$ and $2-p$ for $\{a\}$. So $D=\{\{a\}\}$ at $p=1$, $D=\{\emptyset,\{a\}\}$ at $p=2$, and $D=\{\emptyset\}$ at $p=3$. At $p=2$ both answers are legal; a demand oracle may return either.

**2.2 (b).** Prove that $D(v,p)$ is nonempty for every real $v$ and $p$ on finitely many goods, including none, and that it can be computed from the $2^m$ table entries. Prove that $D(v+c,p)=D(v,p)$ for every constant $c$ and $D(\lambda v,\lambda p)=D(v,p)$ for every $\lambda>0$.

*Solution.* There are $2^m\ge 1$ bundles, so the surplus function attains a maximum on this finite nonempty set; enumerating all bundles and keeping every maximizer computes $D$ exactly. With no goods, $D=\{\emptyset\}$. Adding $c$ adds $c$ to every surplus and multiplying by $\lambda>0$ scales every surplus, and neither changes the set of maximizers. *Grading:* the empty-goods case must be covered (3 points). `CA.demand_nonempty` proves the first claim; quoting it earns credit only with its hypotheses stated.

**2.3 (c).** (i) Give two normalized valuations on one good with different values that return the same demand answer at price $1$, and explain why a demand answer does not determine the objective. (ii) A normalized bidder has $v(a)=v(b)=1$ and $v(ab)=4$. Prove that, at nonnegative item prices, the pair is demanded iff $p_a\le 3$, $p_b\le 3$ and $p_a+p_b\le 4$. Contrast with personalized bundle prices $P(a)=P(b)=1$, $P(ab)=4$.

*Solution.* (i) The additive valuations with weight $2$ and weight $3$ both have $D=\{\{a\}\}$ at price $1$, yet the optimal surplus is $1$ in one and $2$ in the other. A demand query returns a bundle, not a number; by 2.2 even the level of $v$ is invisible. (ii) The pair weakly beats $\emptyset$ iff $4-p_a-p_b\ge 0$, beats $\{a\}$ iff $4-p_a-p_b\ge 1-p_a$, i.e. $p_b\le 3$, and beats $\{b\}$ iff $p_a\le 3$. To charge $4$ for the pair, at least one item price must exceed $1$. At $(1,3)$ the pair is demanded and $a$ is priced exactly at its value; at $(2,2)$ both singles are priced above value. Conversely, charging $1$ for each singleton forces the item-price sum to be $2$, not $4$. Bundle prices can charge $(1,1,4)$ for $a,b,ab$ and leave surplus zero on all three; item prices cannot.

## Week 3. Additive and unit-demand valuations

**3.1 (a).** Additive weights $w=(3,1,2)$ on goods $a,b,c$ at $p=(3,0,5)$. Compute $D$. Then raise $p_b$ to $2$ and check the GS condition for every old maximizer.

*Solution.* Margins $w_j-p_j$ are $0$, $1$, $-3$: $b$ is in every maximizer, $c$ in none, $a$ either way. So $D(p)=\{\{b\},\{a,b\}\}$. At $q=(3,2,5)$ the margins are $0,-1,-3$, so $D(q)=\{\emptyset,\{a\}\}$. Old $\{b\}$: $b$'s price moved, nothing to keep. Old $\{a,b\}$: $a$ is unchanged and $\{a\}\in D(q)$ keeps it. Both old maximizers pass; the tie on $a$ is why GS asks for *some* new maximizer.

**3.2 (b).** On goods $a,b$ let $v(\emptyset)=0$ and $v(S)=1$ for $S\ne\emptyset$. Prove that $v$ is GS and not additive.

*Solution.* Not additive: $v(ab)=1\ne v(a)+v(b)=2$. GS: let $0\le p\le q$, $S\in D(v,p)$ and $U=\{j\in S:p_j=q_j\}$. If $U=\emptyset$, any $T\in D(v,q)$ works, and one exists by 2.2. Otherwise $U\ne\emptyset$, so $S\ne\emptyset$ and $v(U)=v(S)=1$. Then

$$v(U)-q(U)=v(U)-p(U)\ge v(S)-p(S)\ge\max_T\bigl(v(T)-p(T)\bigr)\ge\max_T\bigl(v(T)-q(T)\bigr).$$

The first inequality uses $p(S\setminus U)\ge 0$, which is where nonnegative prices enter. The second holds because $S$ is a maximizer at $p$. The third holds because $q\ge p$ lowers every surplus. So $U\in D(v,q)$ and $U$ keeps every unchanged good. *Grading:* 5 points for locating the use of $p\ge 0$.

**3.3 (c).** (i) Show that the strengthening "for every $T\in D(v,q)$, $T$ keeps the unchanged goods of $S$" is false for the valuation of 3.2, already at $q=p$. (ii) A student proves GS for 3.2 by taking the bundle a demand oracle returns at $q$. Explain what is wrong.

*Solution.* (i) At $p=q=(0,0)$, $D=\{\{a\},\{b\},\{a,b\}\}$. The old maximizer $\{a,b\}$ has both goods unchanged, and the new maximizer $\{a\}$ drops $b$. (ii) GS asserts existence of a new maximizer; the oracle may return $\{a\}$ in (i), which does not keep $b$. A correct proof constructs its witness, as $U$ in 3.2.

## Week 4. Gross substitutes implies submodularity

**4.1 (a).** Let $v(S)=\min(4,\,2[a\in S]+2[b\in S]+4[c\in S])$. Compute $D(v,p)$ at $p=(0,1,2)$ and at $q=(2,1,2)$, and conclude.

*Solution.* Values: $\emptyset 0$, $a2$, $b2$, $c4$, and $4$ for every bundle of two or three goods. Surpluses at $p$: $\emptyset 0$, $a2$, $b1$, $c2$, $ab3$, $ac2$, $bc1$, $abc1$; so $D(p)=\{\{a,b\}\}$. At $q$: $\emptyset 0$, $a0$, $b1$, $c2$, $ab1$, $ac0$, $bc1$, $abc{-1}$; so $D(q)=\{\{c\}\}$. Only $a$'s price rose, $b$ was demanded and kept its price, and no new maximizer contains $b$. So $v$ is not GS. It is submodular: a budget-additive function's marginal values only shrink as the cap is approached (check the marginal of $b$: $2$ at $\emptyset$ and at $\{a\}$, $0$ at $\{c\}$ and at $\{a,c\}$).

**4.2 (b).** Let $v$ be monotone and GS. Prove $v(S+a+b)+v(S)\le v(S+a)+v(S+b)$ for $a,b\notin S$, $a\ne b$, and deduce diminishing marginal values for all $S\subseteq T$.

*Solution.* Let $\delta=v(S+a)-v(S)\ge 0$ and $\Delta=v(S+a+b)-v(S+b)$, and suppose $\Delta>\delta$. Choose $H>v(M)-v(\emptyset)$ and $p_a$ with $\delta<p_a<\Delta$. Let $p$ be $0$ on $S\cup\{b\}$, $p_a$ on $a$ and $H$ elsewhere; $p\ge 0$.

*$S+a+b\in D(p)$.* A bundle containing an $H$-priced good has surplus at most $v(M)-H<v(\emptyset)$, the surplus of $\emptyset$. Any other bundle $T\subseteq S\cup\{a,b\}$ has surplus at most that of $T\cup S$, by monotonicity and zero prices on $S$. The four candidates $S$, $S+a$, $S+b$, $S+a+b$ have surpluses $v(S)$, $v(S+a)-p_a$, $v(S+b)$ and $v(S+a+b)-p_a$. The last exceeds $v(S+b)\ge v(S)$ because $p_a<\Delta$, and is at least $v(S+a)-p_a$ by monotonicity.

*Contradiction.* Raise $p_b$ to $H$, giving $q\ge p$. GS applied to the old maximizer $S+a+b$ gives $T\in D(q)$ with $a\in T$ (and $S\subseteq T$, not needed). $T$ has no $H$-priced good, so $T\subseteq S+a$ and its surplus is at most $v(S+a)-p_a<v(S+a)-\delta=v(S)$, the surplus of $S$ at $q$. So $T\notin D(q)$, a contradiction.

*Extension.* For $S\subseteq T$ and $j\notin T$, write $T=S\cup\{t_1,\dots,t_k\}$ and apply the pairwise inequality with goods $j$ and $t_i$ at $S\cup\{t_1,\dots,t_{i-1}\}$ for $i=1,\dots,k$; the marginal value of $j$ decreases at each step. *Grading:* 4 points for the prohibitive price, 4 for the old maximizer, 4 for using only *some* new maximizer, 3 for the extension.

**4.3 (c).** (i) Prove the lattice inequality $v(X\cup Y)+v(X\cap Y)\le v(X)+v(Y)$ from diminishing marginal values. (ii) Find $X,Y$ violating it for the cardinality valuation $(0,2,2,3)$ on three goods. (iii) Why can the proof in 4.2 not pick the new maximizer?

*Solution.* (i) List $Y\setminus X=\{y_1,\dots,y_k\}$. For each $i$, the marginal value of $y_i$ at $X\cup\{y_1,\dots,y_{i-1}\}$ is at most its marginal value at $(X\cap Y)\cup\{y_1,\dots,y_{i-1}\}$, a subset. Summing telescopes to $v(X\cup Y)-v(X)\le v(Y)-v(X\cap Y)$. (ii) $X=\{a,b\}$, $Y=\{a,c\}$: $v(X\cup Y)+v(X\cap Y)=3+2=5>4=v(X)+v(Y)$. (iii) GS only guarantees that some new maximizer keeps $a$; the proof must bound the surplus of every bundle that could be that witness, which is why it shows every bundle inside $S+a$ that contains $a$ is beaten by $S$.

## Week 5. Submodular, XOS, subadditive

**5.1 (a).** Verify that $(0,2,2,3)$ on three goods is the maximum of the clauses $2e_a$, $2e_b$, $2e_c$ and $e_a+e_b+e_c$, and that it is not submodular.

*Solution.* On a singleton the clauses give $2$ and $1$: maximum $2$. On a pair they give $2$ (the clause of either member) and $2$: maximum $2$. On the grand bundle they give $2$ and $3$: maximum $3$. The marginal value of $c$ is $0$ at $\{a\}$ and $1$ at $\{a,b\}$, so it rises; not submodular.

**5.2 (b).** Prove: (i) the max-of-clauses and supporting-clause forms of XOS are equivalent; (ii) a normalized monotone submodular valuation is XOS; (iii) an XOS valuation is subadditive.

*Solution.* (i) If $v=\max_kw_k$ over a finite nonempty family of nonnegative additive clauses, the clause attaining the maximum at $S$ supports $v$ at $S$, since $w_k(T)\le v(T)$ for every $T$. Conversely, if each $S$ has a supporting clause $a_S$, then $\max_Sa_S(T)\ge a_T(T)=v(T)$ and every $a_S(T)\le v(T)$, so $v$ is the maximum of the finite nonempty family $\{a_S\}$ (it contains $a_\emptyset$). (ii) Order $S=\{s_1,\dots,s_k\}$ and set $a(s_i)=v(\{s_1..s_i\})-v(\{s_1..s_{i-1}\})$, $a(j)=0$ off $S$. Monotonicity gives $a\ge 0$. Telescoping with $v(\emptyset)=0$ gives $a(S)=v(S)$. For any $T$, each $s_i\in T$ contributes its marginal value at the prefix, which is at most its marginal value at the prefix intersected with $T$ by diminishing marginal values; these telescope to $v(T\cap S)\le v(T)$. (iii) With $a$ supporting at $S\cup T$: $v(S\cup T)=a(S\cup T)\le a(S)+a(T)\le v(S)+v(T)$, using nonnegative weights for the middle step.

**5.3 (c).** (i) Show $(0,2,3,5)$ is monotone and subadditive but not XOS. (ii) Test each of $(0,2,2,3)$ and $(0,2,3,5)$ against both neighboring classes. (iii) Show the constant valuation $1$ is monotone and submodular but not XOS, and locate the step of 5.2(ii) that fails.

*Solution.* (i) Monotone by inspection. Subadditivity, by cardinality of the two parts: two singletons $3\le 4$; singleton and disjoint pair $5\le 5$; two overlapping pairs $5\le 6$; the rest follow from monotonicity. A supporting clause at $M$ needs $a(M)=5$ and $a(P)\le 3$ for each pair; each good lies in two of the three pairs, so summing gives $2a(M)\le 9$, contradiction. (ii) $(0,2,2,3)$ is XOS, hence subadditive, and not submodular (5.1). $(0,2,3,5)$ is subadditive and not XOS, hence not submodular; directly, the marginal value rises from $1$ to $2$. (iii) Every XOS valuation has $v(\emptyset)=0$. The constant $1$ has constant marginal value $0$, so it is submodular and monotone, but not normalized; telescoping gives $a(S)=v(S)-v(\emptyset)=0\neq 1$ for $S\ne\emptyset$.

## Week 6. Winner determination

**6.1 (a).** Goods $a,b$. Bidder 1 values bundles containing $a$ at $3$, bidder 2 values bundles containing $a$ at $2$, bidder 3 values bundles containing $b$ at $1$. Each bidder values every other bundle at zero. Find the optimal allocation and value.

*Solution.* $a$ goes to one bidder; the best use is bidder 1 ($3$), and $b$ goes to bidder 3 ($1$). Welfare $4$; any allocation serving bidder 2 instead loses $1$.

**6.2 (b).** Prove that a welfare-maximizing feasible allocation exists for any finite market and any real valuations, and count the feasible allocations. Prove that, viewing each feasible allocation $A$ as an alternative and $V_i(A)=v_i(A_i)$, the VCG welfare of $A$ equals $\sum_iv_i(A_i)$.

*Solution.* A feasible allocation is determined by assigning each good to one bidder or to nobody, so there are $(n+1)^m$ of them, finitely many. The empty allocation is feasible, so the set is nonempty and welfare attains a maximum. `VCG.welfare V A` is $\sum_iV_i(A)=\sum_iv_i(A_i)$ by definition. *Grading:* no credit for assuming an efficient selection procedure.

**6.3 (c).** (i) In 6.1, what does a solver report if it forgets disjointness? (ii) A single bidder on one good has $v(\emptyset)=0$, $v(\{a\})=-1$. Compare the optimum over feasible allocations with the optimum over total assignments, which must give every good to someone. (iii) What is the optimum with no goods?

*Solution.* (i) Giving $a$ to both bidder 1 and bidder 2 "earns" $3+2+1=6$, which is not a feasible value. (ii) Feasible allocations may leave $a$ unsold: optimum $0$. A total assignment must give $a$ to the bidder: $-1$. A total-assignment model is not a replacement for partial allocation without free disposal. (iii) Every bidder gets $\emptyset$, and the optimum is $\sum_iv_i(\emptyset)$, which is $0$ under normalization.

## Week 7. The configuration LP

**7.1 (a).** For the market of week 10 (bidder 1 unit-demand with value $2$, bidder 2 valuing only the pair at $3$), check that $x_{1,a}=x_{1,b}=x_{2,ab}=1/2$ is primal feasible, that $u=(1/2,0)$, $p=(3/2,3/2)$ is dual feasible, and that both have objective $7/2$.

*Solution.* Primal: bidder 1's weights sum to $1$ and bidder 2's to $1/2$; good $a$ appears in $x_{1,a}$ and $x_{2,ab}$, total $1$, and likewise $b$. Objective $\tfrac12\cdot2+\tfrac12\cdot2+\tfrac12\cdot3=7/2$. Dual: bidder 1's net values are $1/2$ for $a$ and $b$, $-1$ for the pair and $0$ for $\emptyset$, all at most $1/2$; bidder 2's are $0$ for the pair and negative or $0$ otherwise, all at most $0$. Objective $1/2+0+3/2+3/2=7/2$. By weak duality both are optimal.

**7.2 (b).** Prove: (i) the indicator of a feasible allocation is primal feasible with objective equal to its welfare; (ii) weak duality; (iii) for $p\ge 0$, $(u,p)$ satisfies all dual constraints of bidder $i$ iff $u_i\ge 0$ and $u_i\ge v_i(D)-p(D)$ for one (equivalently every) $D\in D(v_i,p)$. What oracle information is needed to test this inequality?

*Solution.* (i) $x_{i,S}=[S=A_i]$ is nonnegative; each bidder row sums to $1$; good $j$ lies in at most one $A_i$ by disjointness, so its column sums to at most $1$. The objective is $\sum_iv_i(A_i)$. (ii) For feasible $x$ and $(u,p)$: $\sum_{i,S}x_{i,S}v_i(S)\le\sum_{i,S}x_{i,S}(u_i+p(S))=\sum_iu_i\sum_Sx_{i,S}+\sum_jp_j\sum_i\sum_{S\ni j}x_{i,S}\le\sum_iu_i+\sum_jp_j$, using $x\ge0$ in the first step and $u,p\ge 0$ with the constraints in the last. (iii) The constraints of bidder $i$ say $u_i\ge0$ and $u_i\ge v_i(S)-p(S)$ for all $S$. The latter condition is $u_i\ge\max_S(v_i(S)-p(S))$, and every demanded bundle attains that maximum. The smallest feasible $u_i$ is $\max\bigl(0,\max_S(v_i(S)-p(S))\bigr)$. One demand query gives $D$, then one value query (or table lookup) gives $v_i(D)$. Compare $v_i(D)-p(D)$ with $u_i$; if it is larger, $D$ identifies the violated constraint. In 2.3(i) the same demand answer passes this test at $u_i=3/2$ for weight 2 and fails for weight 3.

**7.3 (c).** One bidder, no goods, $v(\emptyset)=-1$. Compute the integral optimum, the LP optimum and the dual optimum, and say which statement of week 7 or 8 this market defeats.

*Solution.* The only allocation gives $\emptyset$: welfare $-1$. The LP has one variable $x_{1,\emptyset}\in[0,1]$ with objective $-x_{1,\emptyset}$, maximized at $x=0$ with value $0$. The dual minimizes $u\ge 0$ subject to $u\ge -1$: optimum $0$. So the LP optimum is not attained by any allocation's indicator, and the optimal dual utility $0$ is not the bidder's best surplus $-1$. Unconditional fractional dominance in the first welfare theorem fails here; it needs $v_i(\emptyset)\ge 0$.

## Week 8. The welfare theorems

**8.1 (a).** In the opening market ($A$ gets 5 iff its bundle contains $a$, $B$ gets 5 iff it contains $b$, and $C$ gets 8 iff it gets both; all other values are zero), use the prices $(4,4)$ to bound the welfare of every feasible allocation by $10$ without enumerating allocations.

*Solution.* Utilities at $(4,4)$ for the allocation $(a,b,\emptyset)$ are $u=(1,1,0)$, and $(4,4)$ is Walrasian (lab, step 2). For any feasible $B$, $v_i(B_i)\le u_i+p(B_i)$, so $W(B)\le\sum_iu_i+\sum_ip(B_i)\le 2+8=10$, using disjointness and $p\ge 0$ for $\sum_ip(B_i)\le p_a+p_b$.

**8.2 (b).** Prove the integral first welfare theorem for arbitrary real valuations, its fractional part assuming $v_i(\emptyset)\ge0$ for each bidder, and the second welfare theorem for an LP-optimal allocation indicator.

*Solution.* Let $(A,p)$ be Walrasian. *Integral part.* For feasible $B$, demand gives $v_i(B_i)-p(B_i)\le v_i(A_i)-p(A_i)$ for each $i$. Summing, $W(B)\le W(A)-\sum_ip(A_i)+\sum_ip(B_i)$. The $A_i$ are disjoint and every good outside them has price $0$, so $\sum_ip(A_i)=\sum_jp_j$. The $B_i$ are disjoint and $p\ge0$, so $\sum_ip(B_i)\le\sum_jp_j$. Hence $W(B)\le W(A)$. *Fractional part.* Let $u_i=v_i(A_i)-p(A_i)$; demand against $\emptyset$ gives $u_i\ge v_i(\emptyset)\ge0$. For feasible $x$, $v_i(S)\le u_i+p(S)$ for all $S$, so

$$\sum_{i,S}x_{i,S}v_i(S)\le\sum_iu_i\sum_Sx_{i,S}+\sum_jp_j\sum_i\sum_{S\ni j}x_{i,S}\le\sum_iu_i+\sum_jp_j=W(A)-\sum_jp_j+\sum_jp_j=W(A),$$

using $x\ge0$, then $u_i\ge0$ with the bidder constraints and $p\ge0$ with the item constraints. *Second theorem.* Let the indicator of $A$ be LP-optimal. The LP is feasible ($x=0$) and bounded, so strong duality gives a dual optimum $(u,p)$ with $\sum_iu_i+\sum_jp_j=W(A)$. Dual feasibility gives $v_i(A_i)\le u_i+p(A_i)$, so $W(A)\le\sum_iu_i+\sum_ip(A_i)\le\sum_iu_i+\sum_jp_j=W(A)$, the middle step by disjointness and $p\ge0$. Both inequalities are equalities. The first, termwise, gives $v_i(A_i)-p(A_i)=u_i\ge v_i(S)-p(S)$ for all $S$: each $A_i$ is demanded. The second gives $\sum_{j\notin\bigcup_iA_i}p_j=0$ with every term nonnegative, so unallocated goods have price $0$. Prices are nonnegative by dual feasibility, so $(A,p)$ is Walrasian. *Grading:* 5 points each; 3 of the second theorem's 5 points are for deriving zero prices on unallocated goods instead of assuming them.

**8.3 (c).** (i) One bidder, no goods, $v(\emptyset)=-1$: which half of the first welfare theorem holds? (ii) One bidder values good $a$ at $1$, the price is $p_a=2$ and the bidder holds $\emptyset$. Which Walrasian condition fails, and what goes wrong without it?

*Solution.* (i) The integral half holds trivially (one allocation). The fractional half fails: $x=0$ has objective $0>-1$. (ii) The bidder demands $\emptyset$ at $p_a=2$, so demand holds, but $a$ is unallocated with a positive price. Without market clearing, $\sum_ip(A_i)=0<\sum_jp_j$ and the first welfare argument breaks; indeed $\emptyset$ has welfare $0$ while giving $a$ to the bidder has welfare $1$.

## Week 9. Existence under gross substitutes

**9.1 (a).** Two bidders, one good, values $2$ and $1$. Run the ε-auction with $\varepsilon=1/2$. Is the end state an exact Walrasian equilibrium? Bound its welfare loss.

*Solution.* Bidder 1, holding nothing, is offered $a$ at $1/2$ and takes it; $p_a=1/2$. Bidder 2 is offered $a$ at $1$, where $\emptyset$ and $\{a\}$ tie; it holds $\emptyset$, which is demanded, so nothing changes, and the next pass changes nothing either. End: bidder 1 holds $a$ at $p_a=1/2$. This is not exact: at the posted price $1/2$, bidder 2 strictly prefers $a$. It is an ε-equilibrium, and its welfare $2$ is optimal, within the bound $m\varepsilon=1/2$. Exact clearing prices form $[1,2]$.

**9.2 (b).** For a finite market with normalized, monotone GS valuations and a tick $\varepsilon>0$, prove that (i) the auction can always pick a demanded bundle containing the held bundle; (ii) it terminates; (iii) at termination, $W(B)\le W(H)+m\varepsilon$ for every feasible $B$; (iv) an exact Walrasian equilibrium exists.

*Solution.* (i) Initially the empty holdings lie inside any demanded bundle. Inductively, suppose each bidder's holdings lie in some demanded bundle at its current asks. The bidder who moves takes one such bundle and its own asks are unchanged by its bid. For each other bidder, the old demanded bundle contains all the goods it retains. Those goods' asks are unchanged and all other asks weakly increase, so GS gives a new demanded bundle containing the retained goods. (ii) Comparing a winning bundle $D$ with $D\setminus\{j\}$ bounds the new public price of an acquired good by $p_j+\varepsilon\le v_i(D)-v_i(D\setminus\{j\})\le v_i(M)\le V=\sum_k v_k(M)$, by normalization and monotonicity. Without normalization this bound need not hold: the one-good valuation $v(\emptyset)=-2$, $v(\{a\})=0$ is an additive weight-2 valuation shifted by $-2$, so it is monotone and GS. At tick $1$ buying gives surplus $-1$, better than $-2$, and raises the price to $1>v(M)$. Every change in the normalized market raises at least one price by $\varepsilon$, so there are at most $mV/\varepsilon$ changes. The empty sum gives $V=0$ if there are no bidders. (iii) At termination $v_i(H_i)-p(H_i)\ge v_i(B_i)-p(B_i)-\varepsilon|B_i\setminus H_i|$. Positive-price goods are held. Summing: $W(B)\le W(H)+\sum_ip(B_i)-\sum_jp_j+\varepsilon\sum_i|B_i|\le W(H)+m\varepsilon$, by disjointness of $B$. (iv) Run with $\varepsilon_k=1/k$; prices lie in $[0,V]^M$ and allocations in a finite set, so some subsequence has a fixed allocation $H$ and $p^k\to p$. Each inequality $v_i(H_i)-p^k(H_i)\ge v_i(T)-p^k(T)-\varepsilon_k|T|$ passes to the limit; goods unallocated in $H$ had price $0$ throughout. So $(H,p)$ is Walrasian. *Grading:* 4, 3, 4, 4 points; (iv) loses all credit if it assumes the LP is integral.

**9.3 (c).** (i) Two bidders value one good at $1$. Find all Walrasian equilibria, and show that not every combination of demanded bundles clears. (ii) Why is the constant in 9.2(iii) $m$ and not the number of bidders?

*Solution.* (i) If bidder 1 gets $a$, bidder 2 must weakly prefer $\emptyset$, so $p_a\ge 1$, and bidder 1 must weakly prefer $a$, so $p_a\le 1$. The equilibria are $p_a=1$ with $a$ to either bidder. At $p_a=1$ each bidder demands both $\emptyset$ and $\{a\}$, but the choice $(\{a\},\{a\})$ is infeasible and $(\emptyset,\emptyset)$ leaves a positive-price good unsold. (ii) The error term is $\varepsilon\sum_i|B_i\setminus H_i|$, and the comparator's bundles are disjoint, so the sum is at most $m$. Many bidders with empty comparator bundles contribute nothing. Conversely, a single bidder can contribute several items: if it values three items at $1$ each and $\varepsilon=2$, the empty initial allocation is terminal, but giving it all items gains $3>2$. Charging only once per bidder gives a false bound.

## Week 10. Complements break item prices

**10.1 (a).** For the week 10 market, enumerate the feasible allocations, find the integral optimum, and confirm the LP optimum $7/2$.

*Solution.* Each good goes to bidder 1, bidder 2 or nobody: 9 allocations. Bidder 1's value is $2$ if it holds anything; bidder 2's is $3$ only with both goods. The values are $3$ for (pair to bidder 2) and at most $2$ otherwise, so the unique optimum is $3$. The LP optimum is $7/2$ by 7.1.

**10.2 (b).** Prove directly that no Walrasian equilibrium exists, and again from the characterization of week 8.

*Solution.* Directly: an equilibrium allocation is optimal (first welfare theorem), so bidder 2 holds the pair and bidder 1 holds $\emptyset$. Bidder 1 demands $\emptyset$ iff $p_a\ge2$ and $p_b\ge2$. Bidder 2 demands the pair over $\emptyset$ iff $p_a+p_b\le3$. Contradiction. Via the characterization: valuations are normalized, and the LP optimum $7/2$ exceeds every integral value, so no integral point is LP-optimal.

**10.3 (c).** (i) Show bidder 2 is not GS. (ii) Replace bidder 2's pair value $3$ by $c$. For which integers $c\in\{0,\dots,6\}$ does an equilibrium exist? (iii) Run the ε-auction with $\varepsilon=1/2$ on the original market and find where it breaks.

*Solution.* (i) At $p=(1,1)$ bidder 2's only demanded bundle is the pair (surplus $1$). Raise $p_b$ to $5$: surplus of the pair is $-3$, of $\{a\}$ is $-1$, of $\emptyset$ is $0$, so $D=\{\emptyset\}$ and $a$ is lost although its price did not change. (ii) For $c\ge4$, the pair to bidder 2 at $(2,2)$ is an equilibrium: bidder 1 gets surplus $0$ from the empty bundle and either singleton and negative surplus from the pair, bidder 2 has surplus $c-4\ge0$. For $c=0$, giving $a$ to bidder 1 at prices $(0,0)$ is an equilibrium. For $1\le c\le3$ none exists. If bidder 2 holds the pair, the direct argument of 10.2 applies with $3$ replaced by $c<4$. If bidder 1 holds both goods, comparison with each singleton forces both prices to zero; bidder 2 would then strictly prefer the pair to its empty bundle. In the remaining cases bidder 2 holds at most one good, which it values at $0$, so any such good must have price $0$; an unsold good also has price $0$. So some good has price $0$, bidder 1 can get surplus $2$, and it must hold a nonempty bundle with total price $0$. Then both goods have price $0$, and bidder 2's pair has surplus $c>0$, more than its holding gives it. (iii) Bidder 1 takes $a$ at $1/2$; bidder 2 takes the pair at asks $(1,1/2)$; bidder 1 takes $b$ at $1$; bidder 2, holding $a$, retakes the pair at asks $(1,3/2)$; bidder 1 takes $a$ at $3/2$. Now bidder 2 holds $b$ with asks $(2,3/2)$; its only demanded bundle is $\emptyset$, so no demanded bundle contains what it holds. The GS step of 9.2(i) is exactly what fails.

## Week 11. VCG for bundles

**11.1 (a).** Compute VCG allocations and Clarke payments in the week 10 market and in the opening market.

*Solution.* Week 10: the pair goes to bidder 2. Bidder 1 pays $\max W_{-1}-W_{-1}(f)=3-3=0$; bidder 2 pays $2-0=2$. Opening market: $(a,b,\emptyset)$; $A$ pays $8-5=3$, since without $A$ the others' best is $C$'s $8$ and they now get $B$'s $5$; $B$ pays $3$; $C$ pays $10-10=0$.

**11.2 (b).** Prove: (i) lifting bundle reports to outcome reports commutes with replacing bidder $i$'s report, so the general VCG theorem gives truthfulness against every bundle misreport; (ii) the Clarke pivot equals the others' best welfare over allocations giving $i$ nothing; (iii) if $v_i(\emptyset)\ge0$, the truthful utility of $i$ is at least $v_i(\emptyset)\ge 0$; (iv) under normalization a bidder receiving $\emptyset$ pays $0$.

*Solution.* (i) The lift of $b$ is $V_k(A)=b_k(A_k)$; replacing $b_i$ by $w$ then lifting gives $V_k$ for $k\ne i$ and $A\mapsto w(A_i)$ for $i$, which is the lift with $V_i$ replaced. `VCG.isIncentiveCompatible_clarke` needs an allocation rule that maximizes welfare for every outcome profile (the maximizer of 6.2 applied to the lifted values) and quantifies over every outcome report, in particular these lifts. (ii) Emptying $A_i$ keeps $A$ feasible and changes no other bundle, so the others' welfare is unchanged; the maximum over all allocations is therefore attained by one giving $i$ nothing. (iii) Let $B$ attain the pivot with $B_i=\emptyset$ by (ii). Optimality of $f$ gives $W(f)\ge W(B)=v_i(\emptyset)+W_{-i}(B)$, and $i$'s utility is $W(f)-W_{-i}(B)\ge v_i(\emptyset)$. (iv) If $f_i=\emptyset$ and $v_i(\emptyset)=0$, then $W_{-i}(f)=W(f)\ge W_{-i}(B)$, so the payment $W_{-i}(B)-W_{-i}(f)\le 0$, and it is $\ge0$ by `VCG.clarkePayment_nonneg`.

**11.3 (c).** One bidder, no goods, $v(\emptyset)=-1$. Compute the VCG outcome and utility. Which hypothesis of 11.2(iii) and of `VCG.clarke_utility_nonneg` fails?

*Solution.* The only allocation gives $\emptyset$; there are no others, so the pivot and the others' welfare are both the empty sum $0$, and the payment is $0$. Utility $-1<0$. Both $v_i(\emptyset)\ge0$ and "all values nonnegative" fail. Individual rationality is a consequence of a participation hypothesis, not of VCG.

## Week 12. Single-minded bidders and maximal-in-range mechanisms

**12.1 (a).** Run LOS greedy on the bids $(\{a\},5)$, $(\{b\},5)$, $(\{a,b\},8)$. Compute the welfare, the ratio to the optimum, and the pair bidder's critical value.

*Solution.* Densities $5$, $5$ and $8/\sqrt2\approx5.66$. The pair is accepted first and blocks both singles: welfare $8$, optimum $10$, ratio $0.8\ge1/\sqrt2\approx0.707$. The pair bidder wins iff $v/\sqrt2$ beats $5$ in the public order, so its critical value is $5\sqrt2\approx7.07$; the single bidders lose and pay $0$.

**12.2 (b).** (i) Prove that a maximal-in-range mechanism with a fixed finite nonempty range $R$ and Clarke payments computed over $R$ is truthful. (ii) Prove that LOS greedy is monotone in the reported value for a fixed requested bundle.

*Solution.* (i) It is the VCG mechanism with alternatives $R$ and valuations $A\mapsto v_i(A_i)$; apply `VCG.isIncentiveCompatible_clarke`, whose hypothesis that $f$ maximizes welfare over the alternatives holds by construction. (ii) Raising $v_i$ with $S_i$ fixed raises $i$'s density and moves it weakly earlier in the order, leaving the relative order of the other bids unchanged. So the bids now ranked before $i$ are an initial segment of those ranked before it originally. Greedy's decision on a bid depends only on earlier bids, so on that initial segment it accepts exactly what it accepted before; the goods taken before $i$'s turn are a subset of those taken before, and if $S_i$ was disjoint from the old set it is disjoint from the new one. A public, report-independent tie priority keeps the order well defined.

**12.3 (c).** Combine the greedy allocation of 12.1 with Groves payments $p_i=h_i(v_{-i})-\sum_{k\ne i}v_k(f(v))$. Show that the bidder of $\{a\}$ gains by reporting $6$.

*Solution.* Under Groves payments, $i$'s utility is $W(f(\text{reports}))-h_i$ evaluated at true values, and $h_i$ does not depend on $i$'s report. Truthful: greedy picks the pair, true welfare $8$. Reporting $6$: densities $6>5.66>5$, greedy accepts $\{a\}$ then $\{b\}$, true welfare $10$. The bidder gains $2$. Groves payments guarantee truthfulness for exact maximization over a fixed range; this greedy rule does not maximize over one.

## Week 13. Unit demand, matching and ascending prices

**13.1 (a).** Bidder 1 has unit-demand weights $a:4$, $b:3$ and bidder 2 has $a:4$, $b:1$. Run the ε-auction with $\varepsilon=1/2$, compare with $\varepsilon=1$ (guide, week 13), and find the smallest exact clearing prices.

*Solution.* With $\varepsilon=1/2$: bidder 1 takes $a$ ($p_a=1/2$); bidder 2 takes $a$ ($1$); bidder 1 chooses $a$ ($3/2$), breaking a tie: its asks $(3/2,1/2)$ give the same surplus $5/2$ for $a$ and $b$. Choosing $b$ instead would end the auction at $(1,1/2)$ with the same allocation. On the displayed path, bidder 2 takes $a$ ($2$); bidder 1, offered $a$ at $5/2$ and $b$ at $1/2$, takes $b$ ($p_b=1/2$); then nothing changes. End: bidder 1 on $b$, bidder 2 on $a$, prices $(2,1/2)$, welfare $7$. With $\varepsilon=1$ the end prices are $(2,1)$. For the allocation (bidder 1: $b$, bidder 2: $a$) the clearing conditions are $p_a\ge p_b+1$ (bidder 1 prefers $b$), $p_a\le p_b+3$ and $p_a\le 4$ (bidder 2 prefers $a$), and $p_b\le3$; the least solution is $(1,0)$.

**13.2 (b).** Prove that every unit-demand valuation $v(S)=\max_{j\in S}w_j$, $v(\emptyset)=0$, $w\ge0$, is GS, and that keeping one best good from each bundle turns feasible allocations into matchings of equal welfare.

*Solution.* Let $0\le p\le q$, $S\in D(v,p)$, $U$ the unchanged goods of $S$, and $\beta_p,\beta_q$ the optimal surpluses, so $\beta_q\le\beta_p$. If $U=\emptyset$, any new maximizer works. Otherwise let $j^*\in S$ maximize $w$ on $S$. Since $S$ beats $\{j^*\}$, $p(S\setminus\{j^*\})\le0$, so every other good of $S$ has price $0$ (here $p\ge0$ is used). If $j^*\in U$: $v(U)-q(U)=w_{j^*}-p_{j^*}=\beta_p\ge\beta_q$, so $U\in D(v,q)$. If $j^*\notin U$: all goods of $U$ have $q$-price $0$; take any $T_0\in D(v,q)$ and $T=T_0\cup U$, which has value at least $v(T_0)$ and the same price, so $T\in D(v,q)$. For matchings: from each nonempty $A_i$ keep one $j$ with $w_{ij}=v_i(A_i)$; distinct bidders keep distinct goods by disjointness, and welfare is unchanged. A matching is an allocation of singletons with the same welfare.

**13.3 (c).** (i) Show that shifting every price by the same constant can change demand. (ii) Bidder 1 is additive with $5$ per good and bidder 2 is unit-demand with value $4$ ([A] Example 11.32 values). Run the ε-auction with $\varepsilon=1/2$ under this schedule: bidder 1 moves whenever its held bundle is not demanded, otherwise bidder 2 moves if its held bundle is not demanded; a mover takes the first demanded bundle strictly containing its holding in the order $\{a,b\}$, $\{a\}$, $\{b\}$. Each move is one bid, and the final prices of assigned goods are the payments. Compare bidder 1's true utility when it bids straightforwardly and when it bids as if it valued only good $a$, at $5$.

*Solution.* (i) A bidder with value $1$ for good $a$ demands $\{a\}$ at $p_a=0$ and only $\emptyset$ at $p_a=2$: the outside option $\emptyset$ always costs $0$, so a joint shift is not a normalization. (ii) Straightforward bidding. Bidder 1 takes the pair whenever it has lost a good, and bidder 2 takes the cheaper good (good $a$ on ties):

| Bid | Mover | Asks $(a,b)$ | Takes | Prices after |
|---|---|---|---|---|
| 1 | 1 | $(1/2,1/2)$ | $\{a,b\}$ | $(1/2,1/2)$ |
| 2 | 2 | $(1,1)$ | $\{a\}$ | $(1,1/2)$ |
| 3 | 1 | $(3/2,1/2)$ | $\{a,b\}$ | $(3/2,1/2)$ |
| 4 | 2 | $(2,1)$ | $\{b\}$ | $(3/2,1)$ |
| 5 | 1 | $(3/2,3/2)$ | $\{a,b\}$ | $(3/2,3/2)$ |
| 6 | 2 | $(2,2)$ | $\{a\}$ | $(2,3/2)$ |
| 7 | 1 | $(5/2,3/2)$ | $\{a,b\}$ | $(5/2,3/2)$ |
| 8 | 2 | $(3,2)$ | $\{b\}$ | $(5/2,2)$ |
| 9 | 1 | $(5/2,5/2)$ | $\{a,b\}$ | $(5/2,5/2)$ |
| 10 | 2 | $(3,3)$ | $\{a\}$ | $(3,5/2)$ |
| 11 | 1 | $(7/2,5/2)$ | $\{a,b\}$ | $(7/2,5/2)$ |
| 12 | 2 | $(4,3)$ | $\{b\}$ | $(7/2,3)$ |
| 13 | 1 | $(7/2,7/2)$ | $\{a,b\}$ | $(7/2,7/2)$ |

Now bidder 2's asks are $(4,4)$ and its held $\emptyset$ ties with every good at surplus $0$, so nobody moves. Bidder 1 pays $7$ for goods worth $10$: utility $3$. Reduced demand: bidder 1 takes $\{a\}$ at ask $1/2$; bidder 2, offered $(1,1/2)$, takes $\{b\}$; now bidder 1's report is satisfied and bidder 2 holds a good at surplus $7/2$, more than the $3$ it would get from $a$. Bidder 1 pays $1/2$ for a good worth $5$: true utility $9/2>3$. Straightforward bidding is not a dominant strategy in this ascending item auction, although both valuations are GS. The prices are those of this schedule, not prices printed in [A].

## Week 14. Capstone and frontier

**14.1 (a).** In the capstone lab, $v_A(S)=5\,\mathbf{1}_{a\in S}$, $v_B(S)=5\,\mathbf{1}_{b\in S}$ and $v_C(S)=8\,\mathbf{1}_{S=\{a,b\}}$. Recompute the optimum, the demand sets at $(4,4)$, the GS failure for $C$, and the Clarke payments.

*Solution.* Optimum $10$ at $(a,b,\emptyset)$, unique among the sixteen allocations. At $(4,4)$: $D_A=\{\{a\}\}$ (surplus $1$), $D_B=\{\{b\}\}$, $D_C=\{\emptyset,\{a,b\}\}$ (surplus $0$ each). At $(4,5)$: $D_C=\{\emptyset\}$, losing $a$. Clarke payments $(3,3,0)$ as in 11.1.

**14.2 (b).** Prove that the Walrasian prices for $(a,b,\emptyset)$ are exactly the $p\ge0$ with $p_a+p_b\ge8$, $p_a\le5$ and $p_b\le5$, and that this set has no least element.

*Solution.* $A$ demands $\{a\}$ iff $5-p_a\ge0$ (versus $\emptyset$), $5-p_a\ge 5-p_a-p_b$ (versus the pair, true for $p_b\ge0$) and $5-p_a\ge-p_b$ (versus $\{b\}$, implied). So $p_a\le5$, and symmetrically $p_b\le5$. $C$ demands $\emptyset$ iff $8-p_a-p_b\le0$; its single goods are worth $0$ and cost at least $0$. All goods are allocated. Both $(3,5)$ and $(5,3)$ belong to the set, and any lower bound of both is at most $(3,3)$, which has sum $6<8$.

**14.3 (c).** (i) Explain why the VCG charges $(3,3)$ cannot be equilibrium item prices here. (ii) Prove that, for two bidders with normalized monotone valuations, selling all goods as one item by a second-price auction is truthful and achieves at least half the optimum. (iii) Explain why this argument gives only a third, not a half, for three bidders, and what [RTWZ] shows for three bidders.

*Solution.* (i) At $(3,3)$, $C$'s pair has surplus $2>0$, so $C$ demands the pair and the allocation $(a,b,\emptyset)$ does not clear; VCG charges are externalities, not supporting prices. (ii) Each bidder's only relevant number is $v_i(M)$; the second-price auction on that one item is truthful. For any feasible $(S_1,S_2)$, monotonicity gives $v_1(S_1)+v_2(S_2)\le v_1(M)+v_2(M)\le2\max_iv_i(M)$. (iii) With three bidders the same argument gives only $1/3$. [RTWZ] v1 proves that for three bidders, each subadditive or single-minded, a deterministic truthful mechanism guaranteeing $(\sqrt{3}-1)/2+12/\log m$ needs $\exp(\Omega(\sqrt{m}/\log m))$ bits (Theorem 4.1), while a non-truthful polynomial protocol achieves $1/2$. That is a statement about a mixed class; it does not settle the question for purely subadditive bidders.

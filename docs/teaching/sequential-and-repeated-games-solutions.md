# Sequential-move and repeated games: worked solutions

Solutions to the [exercise dossier](sequential-and-repeated-games-exercises.md) of the [course guide](sequential-and-repeated-games.md). The prisoner's dilemma has $T=5$, $R=3$, $P=1$ and $S=0$, and values are normalized discounted sums with $0\le\delta<1$, unless an exercise says otherwise. Every number below can be checked by hand; the steps are written so that an instructor can present them at the board. The *Check* line of each exercise in the dossier says whether the example itself is Lean-checked or worked arithmetic.

## Week 1

**E1.1.**

1. The four terminal histories and their probabilities are (H, L) with $p/3$, (H, R) with $(1-p)/3$, (T, L) with $2p/3$ and (T, R) with $2(1-p)/3$. Each is the chance probability times the choice probability along the path.

2. The sum is $\tfrac13(p+1-p)+\tfrac23(p+1-p)=1$.

3. The expected payoff is

    $$
    3\cdot\tfrac p3+1\cdot\tfrac{2(1-p)}3=p+\tfrac23-\tfrac{2p}3=\tfrac23+\tfrac p3 .
    $$

    It increases in $p$, so $p=1$ is best, with payoff 1. Note that the player's choice cannot depend on the coin: she has one information set.

**E1.2.** There are five terminal histories: face 1; face 2 then a; face 2 then b; face 3 then a; face 3 then b. Choosing a at both decisions gives $\tfrac12\cdot2+\tfrac12\cdot1+0\cdot0=\tfrac32$. Choosing a after face 2 and b after face 3 gives $\tfrac12\cdot2+\tfrac12\cdot1+0\cdot5=\tfrac32$ as well. The face of probability 0 stays because the strategy set depends on it: the player has a decision there and a plan must say what she would do. Deleting it would delete a coordinate of every strategy. In Week 7 such zero-probability parts of a tree are exactly where Bayes' rule says nothing, so they must be visible.

**E1.3.** First, the histories record different moves: chance and the player did different things, and a later week's analysis, for example of what a player can infer or remember, depends on that. Second, the payoff of a history is data that a modeler may change. If we later pay (H, R) differently, the two histories must already be separate objects. Equal payoffs are a coincidence of numbers, not an identity of outcomes.

## Week 2

**E2.1.**

1. One information set containing both states; 2 pure strategies, Up and Down.

2. Two information sets, one per state; $2\times2=4$ pure strategies.

3. The strategies are (one ↦ Up, two ↦ Up), (one ↦ Up, two ↦ Down), (one ↦ Down, two ↦ Up) and (one ↦ Down, two ↦ Down).

**E2.2.** (a) $2\cdot3\cdot2=12$. (b) The entrant has one decision node with two actions, so 2 strategies; the incumbent has one node with two actions, so 2 strategies. The strategic form is $2\times2$. (c) Four of her six histories have two moves and two have one move, so $2^4\cdot1^2=16$.

**E2.3.** A strategy assigns one action to each information set. Both states lie in one information set, so the plan must choose one action for both; "Up in state one, Down in state two" assigns two different actions to one set. It would require the player to know the state. If one pretended it was allowed, it would earn 1 for sure. The best she can actually achieve is $\tfrac12$: Up earns 1 in state one only, Down earns 1 in state two only, and any randomization between them also earns $\tfrac12$ under the uniform prior. Randomization cannot recover information.

## Week 3

**E3.1.**

1. Apart from the trivial subgames at terminal histories, the subgame roots are the initial history and the history In. Player 2's two nodes after In form one information set, so neither is the root of a subgame.

2. In the simultaneous game, (a, c) and (b, d) are pure Nash equilibria: against c, player 1 prefers a (3 > 0) and against a, player 2 prefers c (1 > 0); similarly for (b, d). (a, d) and (b, c) are not. For the mixed equilibrium, let player 1 choose a with probability $p$ and player 2 choose c with probability $q$. Player 2 is indifferent when $p\cdot1=(1-p)\cdot3$, so $p=\tfrac34$. Player 1 is indifferent when $3q=1-q$, so $q=\tfrac14$. Each player's payoff is

    $$
    \tfrac34\cdot\tfrac14\cdot3+\tfrac14\cdot\tfrac34\cdot1=\tfrac9{16}+\tfrac3{16}=\tfrac34
    $$

    for player 1 and, by the same calculation with roles exchanged, $\tfrac34$ for player 2.

3. A subgame perfect equilibrium plays a Nash equilibrium after In and is optimal at the root given it. If (a, c) is played, player 1 compares 3 with 1 and chooses In. If (b, d) is played, she compares 1 with 1 and either choice is optimal: there are subgame perfect equilibria with In and with Out. If the mixed equilibrium is played, she compares $\tfrac34$ with 1 and chooses Out. So there are four subgame perfect equilibria in which player 1's first move is pure: (In, a; c), (In, b; d), (Out, b; d) and (Out, mixed; mixed). With (b, d) she may also randomize between In and Out.

**E3.2.** Player 1's strategy is (Out, a); player 2's is d. Player 1's payoff is 1. Her alternatives are (In, a), which gives 0 against d, and (In, b), which gives 1: no alternative gives more than 1. Player 2's choice is never reached, so every alternative leaves her payoff at 3. So the profile is a Nash equilibrium. It is not subgame perfect: in the subgame after In, (a, d) is not a Nash equilibrium, since player 1 would gain 1 by switching to b.

**E3.3.** The node after (In, a) shares an information set with the node after (In, b). A subtree rooted there contains one member of that set but not the other, so it cuts the information set. A plan assigning c to the shared information set still prescribes c at (In, a), just as it does at (In, b). The subtree and the prescription there are defined. What fails is treating the two pieces as independent subgames: choosing c in one and d in the other would not give a legal plan in the original game.

**E3.4.** With the payoffs of Week 4, (Out, Fight) and (Out, Accommodate) both produce the terminal history Out, with payoffs (1, 3). They differ at the history In, which neither reaches. (Out, Fight) is a Nash equilibrium but not subgame perfect, because in the subgame after In, Fight gives the incumbent 0 and Accommodate gives 1. (Out, Accommodate) is not even a Nash equilibrium: against Accommodate the entrant gets 2 by entering instead of 1. The unique subgame perfect equilibrium is (In, Accommodate).

## Week 4

**E4.1.**

1. After In, the incumbent compares Fight (0) with Accommodate (1) and accommodates. At the root, the entrant compares Out (1) with In followed by Accommodate (2) and enters. The backward-induction profile is (In, Accommodate), with payoffs (2, 1).

2. The strategic form has rows Out and In and columns Fight and Accommodate. Out gives (1, 3) in both columns; (In, Fight) gives (0, 0); (In, Accommodate) gives (2, 1). Pure Nash equilibria: (In, Accommodate), and (Out, Fight), since against Fight the entrant prefers Out (1 > 0) and against Out the incumbent is indifferent. (Out, Accommodate) is not one, since the entrant would enter, and (In, Fight) is not one, since the incumbent would accommodate.

3. (Out, Fight) is a Nash equilibrium because the incumbent's threat is never tested. It is not subgame perfect, because in the subgame after In fighting gives the incumbent 0 < 1. The threat is not credible.

**E4.2.** In High demand the incumbent accommodates (2 > 0), giving the entrant 3; in Low demand she fights (1 > 0), giving the entrant 0. Entering is worth $\tfrac12\cdot3+\tfrac12\cdot0=\tfrac32$ to the entrant, more than the 1 from Out, so she enters. The backward-induction profile is: In; Accommodate in High, Fight in Low. The incumbent's expected payoff is $\tfrac12\cdot2+\tfrac12\cdot1=\tfrac32$. Chance nodes are handled by expected continuation payoffs, as in the Atlas theorem for trees with chance.

**E4.3.** After In the incumbent is indifferent (1 = 1). If she fights, the entrant compares 1 with 0 and stays out; if she accommodates, the entrant enters. The two backward-induction profiles are (Out, Fight) with outcome (1, 3) and (In, Accommodate) with outcome (2, 1). Both are subgame perfect. Backward induction gives existence, not uniqueness, and the outcomes can differ.

**E4.4.**

1. Every move changes the mover, so successive movers differ; the root is player 1's; every leaf (no stones left) has a winner, the player who took the last stone, paid 1, with 0 for the other. Zermelo's theorem, in the form of Karlin and Peres, Theorem 1.2.2, guarantees that one player has a strategy that wins against every strategy of the opponent.

2. Label a position by the number of stones left and the player to move. With 0 stones the player to move has lost. From 1 or 2 the mover wins by taking everything. From 3, every move leaves 1 or 2 to the opponent, who wins: 3 is lost for the mover. From 4 the mover takes 1 and leaves 3; from 5 the mover takes 2 and leaves 3. So player 1 wins from 5, by taking 2.

3. Player 1 moves at six histories: the start (5 stones); after (take 1, take 1), with 3 stones; after (take 1, take 2), with 2; after (take 2, take 1), with 2; after (take 2, take 2), with 1; and after (take 1, take 1, take 1, take 1), with 1. The last two have one move. A winning strategy must take 2 at the start, leaving 3. Player 2 then takes 1, leaving 2, or 2, leaving 1. After (take 2, take 1) player 1 must take 2; after (take 2, take 2) her only move takes the last stone. Her choices at the two histories that begin with "take 1" are never reached when she takes 2 at the start, so they are free: $2\cdot2=4$ winning strategies. Player 2 has none: if she had one, it would beat player 1's winning strategy, and both players would get 1 at the same leaf.

4. Suppose $s_1$ wins for player 1 against every strategy of player 2, and $s_2$ wins for player 2 against every strategy of player 1. Play $(s_1,s_2)$. It reaches one leaf. That leaf pays 1 to player 1 because $s_1$ wins, and 1 to player 2 because $s_2$ wins. But every leaf of a win-lose tree pays 1 to exactly one player. Contradiction.

**E4.5.** Existence. A leaf has its unique profile. At a node owned by $i$ with children $t_0,\dots,t_n$, take by induction a backward-induction profile $\tau_k$ of each child. The finitely many numbers "payoff of $i$ under $\tau_k$" have a maximum, attained at some $a$ because there is at least one child. Choose $a$ at the node and $\tau_k$ below. This is a backward-induction profile.

Subgame perfection. It suffices to show that a backward-induction profile $\tau$ is a Nash equilibrium of its tree: its restrictions to subtrees are backward-induction profiles by definition, so the same argument applies to every subtree. At a leaf there is nothing to show. At a node owned by $i$ where $\tau$ chooses $a$, consider a deviation by player $j$. If $j\neq i$, the action at the node is unchanged and the deviation happens inside $t_a$, where by induction $\tau_a$ is a Nash equilibrium, so $j$ does not gain. If $j=i$, she may switch to $a'$ and deviate inside $t_{a'}$. By induction she gets at most the payoff of $\tau_{a'}$ in $t_{a'}$, which by the choice of $a$ is at most the payoff of $\tau_a$. This is the structure of the Atlas proof `MathlibExt.GameTheory.PerfectInfoGame.Profile.IsBackwardInduction.isNash`.

**E4.6.** Label positions as in E4.4, now with removals of 1 or 3. With 0 stones the mover has lost; 1 is won (take 1); 2 is lost (only move: to 1); 3 is won (take 3); 4 is lost (moves to 3 or 1, both won for the opponent); 5 is won, by taking 1 (to 4) or 3 (to 2). Both first moves leave a lost position, so both are optimal at the root: backward induction has a tie there. The loser is also indifferent at lost positions, since every move loses. There are several backward-induction profiles; they reach different terminal histories (for example 5 → 4 → 3 → 2 → 1 → 0, or 5 → 2 → 1 → 0), but every one is a win for player 1, so every backward-induction outcome pays (1, 0).

## Week 5

**E5.1.**

1. At the two histories H and T, before her first move, her record is empty. At (H, U) and at (T, U) it is the single entry "first set, U".

2. Yes. Her first information set contains H and T, which have the same, empty, record; her second contains (H, U) and (T, U), which have the same record. She does not know the coin, but she never forgets her own move.

3. Now the second set contains (H, U), whose record is "first set, U", and (T, D), whose record is "first set, D". The records differ, so perfect recall fails: at the second set she has forgotten whether she chose U or D.

**E5.2.**

1. Player 1's last sets are {(L, l), (L, r)}, with record "L" at both, and {(R, l), (R, r)}, with record "R" at both. Her first set has an empty record. She has perfect recall. Player 2 moves once, with an empty record at both members of her set, so she too has perfect recall. Not seeing player 1's move is not a failure of recall.

2. The set {(L, l), (R, l)} contains histories with records "L" and "R". Perfect recall fails, although player 1 now sees player 2's move: she has forgotten her own.

**E5.3.** (a) At the first junction her record is empty. The second junction is reached only by Continue at the first, so its record is "junction set, Continue". Both junctions are in the same information set but their records differ: perfect recall fails.

(b) Suppose a path visits an information set $I$ of player $i$ at an earlier history $h$ and a later history $h'$. The record at $h'$ contains every entry of the record at $h$ plus at least the entry "$I$, the action chosen at $h$". So the record at $h'$ is longer than the record at $h$, and they differ. Since $h$ and $h'$ are in the same information set, perfect recall fails. Hence under perfect recall no path visits an information set of $i$ twice.

## Week 6

**E6.1.**

1. The information set at the root is consistent with every plan, and $\mu(L\cdot)=0.3+0.1=0.4$, so $\beta(\text{root})(L)=\tfrac25$. The later information set, call it $J$, is consistent with a plan exactly when the plan chooses L at the root: La and Lb. So $\beta(J)(a)=\tfrac{0.3}{0.4}=\tfrac34$. The masses on Ra and Rb do not enter: after R the set $J$ is unreachable.

2. Against l: under $\mu$, the history (L, l, a) has mass 0.3, (L, l, b) has 0.1 and R has $0.4+0.2=0.6$. Under $\beta$: $\tfrac25\cdot\tfrac34=0.3$, $\tfrac25\cdot\tfrac14=0.1$ and $\tfrac35=0.6$. Against r the calculation is the same with r in place of l. The laws agree against every pure plan of player 2, and therefore against every mixed one.

3. The product rule gives La $=\tfrac25\cdot\tfrac34=\tfrac3{10}$, Lb $=\tfrac1{10}$, Ra $=\tfrac35\cdot\tfrac34=\tfrac9{20}$ and Rb $=\tfrac3{20}$. This is not $\mu$, which had 0.4 and 0.2 on Ra and Rb, but it is equivalent: Ra and Rb produce the same terminal history, and their total mass is 0.6 in both. Realization equivalence identifies plans that differ only at unreachable information sets.

**E6.2.**

1. Under the lottery, (L, A) has mass $\tfrac12\cdot\tfrac12=\tfrac14$: chance chooses L and the lottery chooses AA. Likewise (L, B), (R, A) and (R, B) have mass $\tfrac14$ each. Under independent randomization each has mass $\tfrac12\cdot\tfrac12=\tfrac14$. The laws agree.

2. The lottery puts mass $\tfrac12$ on AA and on BB, and 0 on AB and BA. Independent randomization puts $\tfrac14$ on each of the four plans. The laws differ.

3. Kuhn's theorem speaks about the law of terminal histories, the law that payoffs depend on. Kuhn's formula applied to the lottery gives $\beta(x)(A)=\beta(y)(A)=\tfrac12$, which is the independent strategy: same terminal-history law, different plan law. Here the decisions at x and y are mutually exclusive, so correlation between them can never show up in play.

**E6.3.**

1. The terminal histories are Exit (at the first junction), Continue-then-Exit, and Continue-then-Continue, with behavior masses $1-p$, $p(1-p)$ and $p^2$; at $p=\tfrac12$ Continue-then-Exit has mass $\tfrac14$. A pure plan chooses one action for the information set and uses it at both visits: the plan Exit produces Exit and the plan Continue produces Continue-then-Continue. So every mixed strategy gives Continue-then-Exit mass 0, and no mixed strategy reproduces the behavior law when $0<p<1$.

2. Let the behavior strategy choose A with probability $p$ at the first set and $q$ at the second. Matching the lottery requires AB and BA to have mass 0: $p(1-q)=0$ and $(1-p)q=0$. The first forces $p=0$ or $q=1$, the second $p=1$ or $q=0$, so $(p,q)$ is $(0,0)$ or $(1,1)$. Then AA has mass 0 or 1, never $\tfrac12$. No behavior strategy reproduces the lottery.

## Week 7

**E7.1.**

1. The evidence for a pass is

    $$
    \tfrac13\cdot\tfrac34+\tfrac23\cdot\tfrac14=\tfrac14+\tfrac16=\tfrac5{12}.
    $$

    The posterior of H is $\tfrac{1/4}{5/12}=\tfrac35$.

2. After a failure, the masses are $\tfrac13\cdot\tfrac14=\tfrac1{12}$ and $\tfrac23\cdot\tfrac34=\tfrac12$, so the evidence is $\tfrac7{12}$ and the posterior of H is $\tfrac{1/12}{7/12}=\tfrac17$. Check:

    $$
    \tfrac5{12}\cdot\tfrac35+\tfrac7{12}\cdot\tfrac17=\tfrac14+\tfrac1{12}=\tfrac13,
    $$

    the prior.

3. The two histories have masses $\tfrac14$ and $\tfrac16$, summing to $\tfrac5{12}$. The belief is $\tfrac35$ on (H, pass) and $\tfrac25$ on (L, pass). In division-free form, $\mu(H,\text{pass})\cdot\tfrac5{12}=\tfrac14$ and $\mu(L,\text{pass})\cdot\tfrac5{12}=\tfrac16$; since $\tfrac5{12}\neq0$ these equations have exactly one solution.

4. Void has evidence $\tfrac13\cdot0+\tfrac23\cdot0=0$. The division-free equations become $\mu\cdot0=0$, true for every $\mu$: Bayes' rule imposes nothing. The Atlas finite update divides by zero evidence and, by Lean's convention $x/0=0$, returns the zero function; its weights sum to 0, not 1, so it is not a probability vector. A belief after void has to come from somewhere else, for example a refinement such as sequential consistency.

**E7.2.**

1. Under separation, wages are 2 after education and 1 without. Type H educates if $2-c_H\ge1$, that is $c_H\le1$. Type L does not mimic if $1\ge2-c_L$, that is $c_L\ge1$. So separation is an equilibrium exactly when $c_H\le1\le c_L$.

2. If L educated and H did not, wages would be 1 after education and 2 without. Type L would earn $1-c_L<2$ and could get 2 by not educating. So this is never an equilibrium.

3. Under pooling on 0, the wage without education is $1+\tfrac13=\tfrac43$. With belief $\mu_1$ after education, a type with cost $c$ educates profitably only if $1+\mu_1-c>\tfrac43$. Type L has the higher cost, so the binding type is H. Pooling on 0 is an equilibrium exactly when $\mu_1\le\tfrac13+c_H$. In particular it is an equilibrium for every cost with the pessimistic belief $\mu_1=0$, and for every belief when $c_H\ge\tfrac23$.

4. Under pooling on 1, the wage after education is $\tfrac43$. With belief $\mu_0$ after no education, type L stays if $\tfrac43-c_L\ge1+\mu_0$, that is $c_L\le\tfrac13-\mu_0$; type H then stays too, since $c_H<c_L$. Such a belief exists exactly when $c_L\le\tfrac13$, and the most pessimistic belief $\mu_0=0$ works exactly then.

**E7.3.**

1. If the receiver duels she gets $\mu$; if not, $1-\mu$. She duels when $\mu>\tfrac12$, declines when $\mu<\tfrac12$, and may do anything, including mixing, when $\mu=\tfrac12$.

2. If both types drink beer, the posterior after beer is the prior, $\tfrac1{10}<\tfrac12$, so there is no duel after beer. The strong type gets $1+2=3$ from beer; quiche gives her at most 2, so she never deviates. The weak type gets $0+2=2$ from beer. If the receiver duels with probability $r$ after quiche, quiche gives the weak type $1+2(1-r)$. She does not deviate exactly when $1+2(1-r)\le2$, that is $r\ge\tfrac12$. The receiver can duel with probability at least $\tfrac12$ only if $\mu_q\ge\tfrac12$. Quiche is off the path, so any such belief is allowed. The equilibria are: $\mu_q>\tfrac12$ with $r=1$, and $\mu_q=\tfrac12$ with $\tfrac12\le r\le1$.

3. If both eat quiche, the posterior after quiche is $\tfrac1{10}$ and there is no duel. The weak type gets 3 and never deviates. The strong type gets 2 from quiche, and $1+2(1-r_b)$ from beer if the receiver duels with probability $r_b$ after beer. She does not deviate exactly when $r_b\ge\tfrac12$, which requires $\mu_b\ge\tfrac12$. The equilibria are: $\mu_b>\tfrac12$ with $r_b=1$, and $\mu_b=\tfrac12$ with $\tfrac12\le r_b\le1$.

4. If the strong type drinks beer and the weak type eats quiche, the receiver learns the type: she declines after beer and duels after quiche. The weak type gets $1+0=1$, but beer would give her $0+2=2$. If the strong type eats quiche and the weak type drinks beer, the receiver duels after beer and declines after quiche. The weak type gets $0+0=0$, but quiche would give her $1+2=3$. Neither is an equilibrium.

5. In pooling on quiche, the weak type's equilibrium payoff is 3, and beer can give her at most $0+2=2$. Beer is equilibrium-dominated for the weak type, so the intuitive criterion requires $\mu_b=0$ after beer. Then the receiver declines after beer, and the strong type gets $1+2=3>2$ by drinking beer. This family fails the criterion. In pooling on beer, the strong type's equilibrium payoff is 3 and quiche gives her at most 2: quiche is equilibrium-dominated for the strong type. The criterion then requires $\mu_q=1$, the receiver duels after quiche, and the weak type gets $1+0=1<2$ from quiche. No type gains, so this family, with $\mu_q=1$, passes.

6. Let the weak type eat quiche with probability $\varepsilon$ and the strong type with probability $\varepsilon^2$. The posterior of weak after quiche is

    $$
    \frac{\varepsilon/10}{\varepsilon/10+9\varepsilon^2/10}=\frac1{1+9\varepsilon},
    $$

    which tends to 1 as $\varepsilon\to0$. With probabilities $a\varepsilon$ and $b\varepsilon$ for positive $a,b$, the limit is $\tfrac{a}{a+9b}$, so, because both types have positive prior probability, every belief at the off-path message is such a limit. With a type of prior probability zero this fails (E7.5, part 4). Consistency in the sense of sequential equilibrium restricts beliefs in longer games, not here; the intuitive criterion is a different, stronger requirement.

**E7.4.** Let the weak type have probability $\tfrac35$. Pooling on beer gives posterior $\tfrac35>\tfrac12$ after beer, so the receiver duels; the weak type gets 0 and quiche gives her at least 1. Pooling on quiche makes the receiver duel after quiche; the strong type gets 0 and beer gives her at least 1. The separating profiles fail exactly as in E7.3, part 4, whatever the prior. So there is no pure equilibrium.

For the hybrid profile, the probability of beer is $\tfrac25+\tfrac35\cdot\tfrac23=\tfrac45$, and the posterior of weak after beer is $\tfrac{2/5}{4/5}=\tfrac12$. The receiver is indifferent there, so duelling with probability $\tfrac12$ is a best reply. Quiche is drunk only by the weak type, so the posterior after quiche is 1 and duelling is the best reply. The weak type gets $0+2\cdot\tfrac12=1$ from beer and $1+0=1$ from quiche: she is indifferent, so mixing is optimal. The strong type gets $1+2\cdot\tfrac12=2$ from beer and $0+0=0$ from quiche, so beer is optimal. Every incentive holds; this is an equilibrium.

**E7.5.**

1. The histories (high, a) and (low, a) have reach $\tfrac13\cdot\tfrac34=\tfrac14$ and $\tfrac23\cdot\tfrac14=\tfrac16$, so the belief after a is $\tfrac35$ on high and $\tfrac25$ on low. Accepting is then worth $\tfrac35-\tfrac25=\tfrac15>0$, so accepting is the best reply. After b the reaches are $\tfrac1{12}$ and $\tfrac12$, the belief is $\tfrac17$ on high, and accepting is worth $\tfrac17-\tfrac67=-\tfrac57<0$, so rejecting is the best reply.

2. High gets $3-3=0$ from a (accepted) and $0-0=0$ from b (rejected), and $0-1=-1$ from z (rejected). Low gets $2-2=0$ from a, 0 from b and $-1$ from z. Each type is indifferent between a and b, so mixing between them is optimal, and z loses.

3. Message z is never sent, so its information set has reach 0 and Bayes consistency puts no restriction on the belief $q$ there. Rejecting after z is a best reply exactly when accepting is worth at most 0, that is $q(\text{high})-q(\text{low})\le0$, or $q(\text{high})\le\tfrac12$. So the assessment is a weak perfect Bayesian equilibrium exactly when the belief after z puts weight at most $\tfrac12$ on high. If the receiver accepted after z, high would get $3-1=2>0$ by sending z, so no belief makes that assessment an equilibrium.

4. Message 1 is never sent, so its information set has reach 0, and on-path consistency allows any belief there, including weight 1 on B. Under a completely mixed sender strategy each type sends message 1 with positive probability, so the history (A, 1) has positive reach while (B, 1) has reach $0\cdot\sigma_B(1)=0$. The Bayes posterior after message 1 is therefore all on A, for every completely mixed strategy, and so is every limit of such posteriors. Consistency in the sense of sequential equilibrium excludes the belief on B, which on-path consistency allows.

## Week 8

**E8.1.**

1. After a history $h$ of two rounds, player $i$'s total payoff is her payoff in $h$, a number fixed by $h$, plus her round-3 stage payoff. Adding a constant does not change the ranking of round-3 actions. The subgame still uses contingent plans. Any profitable stage deviation at $h$ can be played by a plan that changes only the action there. Conversely, any profitable plan deviation must improve the stage payoff at $h$, since no further round remains. Thus a profile is Nash in this subgame exactly when its prescribed actions at $h$ form a stage Nash equilibrium.

2. Induction on $k$, the number of rounds remaining. For $k=1$: by part 1, the round-3 profile after every two-round history must be a stage Nash equilibrium, and in the prisoner's dilemma D strictly dominates C ($5>3$ and $1>0$), so the only one is (D, D). For the step, suppose that after every history with $k$ rounds remaining both defect in all remaining rounds. Take a history with $k+1$ rounds remaining. Whatever is played now, the continuation is $k$ rounds of (D, D), worth $kP=k$ to each player. For each player, the continuation therefore adds the same constant whether that player cooperates or defects now. Defection is still the unique best reply for either player, so the current action profile must be (D, D). This argument covers histories that are never reached, including histories in which both players cooperated.

3. Under "always defect", after every history the continuation is (D, D) in every remaining round, and no single change pays: a player who switches to C in one round gets 0 instead of 1 then, and the opponent still defects in every later round. By the finite one-shot principle, the profile is subgame perfect.

4. In round 1 a player who switches from C to D gets 5 instead of 3, and the continuation, "always defect", is unchanged. She gains 2.

**E8.2.**

1. Against C, D is the best reply (5); against D, D (1); against R, R (3). The pure Nash equilibria are (D, D) and (R, R). (C, C) is not one: each player gains 1 by switching to D.

2. In period 2 the prescribed profile, (R, R) or (D, D), is a stage equilibrium after every history, so the period-2 subgames are in equilibrium. In period 1, conforming gives $4+3\delta$. Switching to D gives $5+\delta\cdot1$, since period 1 is no longer (C, C). Switching to R gives $0+\delta$. The profile is subgame perfect exactly when $5+\delta\le4+3\delta$, that is $\delta\ge\tfrac12$. At $\delta=1$, the undiscounted case, it is subgame perfect with total payoff $4+3=7$ each.

**E8.3.** E8.1 used that the stage game has a unique equilibrium, so that every continuation was the same whatever happened now. In E8.2 there are two stage equilibria with different payoffs, and the profile chooses between them depending on period 1: (R, R), worth 3, after cooperation and (D, D), worth 1, after anything else. That difference of 2, weighted by $\delta$, pays for resisting the gain of 1 from defecting.

**E8.4.** Period-3 subgames are in equilibrium, as in E8.2. After any non-pristine history of length 1, both play D in periods 2 and 3, and nothing done in period 2 changes period 3, so each period is a stage equilibrium. After the pristine history of length 1, conforming gives $4+3\delta$ from period 2 on, switching to D gives $5+\delta$, and switching to R gives $0+\delta$; the test is $\delta\ge\tfrac12$. In period 1, conforming gives $4+4\delta+3\delta^2$, switching to D gives $5+\delta+\delta^2$, and switching to R gives less. The test is $1\le3\delta+2\delta^2$, which holds exactly when $\delta\ge\tfrac{\sqrt{17}-3}4\approx0.281$. Both tests hold exactly when $\delta\ge\tfrac12$.

## Week 9

**E9.1.** (a) The value is

$$
(1-\delta)\,5\,(1+\delta^2+\delta^4+\cdots)=\frac{5(1-\delta)}{1-\delta^2}=\frac5{1+\delta}.
$$

(b) It is the stream (a) shifted by one period, so its value is $\delta\cdot\tfrac5{1+\delta}=\tfrac{5\delta}{1+\delta}$.

(c) The value is $(1-\delta)\cdot5+\delta\cdot1=5-4\delta$: period 0 contributes $(1-\delta)\cdot 5$, and the constant stream of ones from period 1 is worth 1, weighted by $\delta$.

The Bellman decomposition for (a) is

$$
(1-\delta)\cdot5+\delta\cdot\frac{5\delta}{1+\delta}=\frac{5(1-\delta^2)+5\delta^2}{1+\delta}=\frac5{1+\delta}.
$$

**E9.2.** Period 0: player 1 plays C and player 2 plays C. Period 1: player 1 plays D, and player 2 copies player 1's C. Period 2: C and D. Period 3: D and C. Period 4: C and D. From period 1 on the play alternates (D, C), (C, D). Player 1's stream is 3, 5, 0, 5, 0, …, worth $(1-\delta)\cdot3+\delta\cdot\tfrac5{1+\delta}$. Player 2's stream is 3, 0, 5, 0, 5, …, worth $(1-\delta)\cdot3+\delta\cdot\tfrac{5\delta}{1+\delta}$. At $\delta=\tfrac12$ these are $\tfrac32+\tfrac53=\tfrac{19}6$ and $\tfrac32+\tfrac56=\tfrac73$.

**E9.3.** (a) At $\delta=0$ only period 0 counts: the value is $u_0$, and a player maximizes today's payoff alone. (b) At $\delta=1$ the normalization factor is 0 and the series $\sum_t 3$ diverges, so the expression $0\cdot\infty$ has no value. The bound used for summability, $\sum_t\delta^t=1/(1-\delta)$, needs $\delta<1$. Undiscounted criteria such as the limit of means exist, but they are different payoff criteria with different theorems.

**E9.4.** The difference of the values is $(1-\delta)\sum_{t\ge n}\delta^t(u_t-u'_t)$. Each term has absolute value at most $2M\delta^t$, so the difference is at most $(1-\delta)\cdot2M\cdot\delta^n/(1-\delta)=2M\delta^n$. The bound is attained by $u_t=M$ and $u'_t=-M$ for $t\ge n$, with the same values before $n$. This is the normalized form of the Atlas truncation bound: the unnormalized tail is at most $M\delta^n/(1-\delta)$ for each stream.

## Week 10

**E10.1.**

1. Let the punisher cooperate with probability $q$. The punished player gets $3q$ from C and $5q+(1-q)=1+4q$ from D. The best reply is D, worth $1+4q$, which is smallest at $q=0$. The minmax value of each player is 1.

2. Let $\sigma^*$ be a Nash equilibrium. Player $i$'s payoff is $u_i(\sigma^*)=\max_{a_i}u_i(a_i,\sigma^*_{-i})$, because $\sigma^*_i$ is a best reply. The right side is at least $\min_{\sigma_{-i}}\max_{a_i}u_i(a_i,\sigma_{-i})=v_i$, taking $\sigma_{-i}=\sigma^*_{-i}$, which is a profile of independent mixtures, as the minmax convention requires.

3. Mutual cooperation gives 3, which is 2 above the minmax value. The unique stage equilibrium (D, D) gives exactly 1, the minmax value.

**E10.2.** If the column player must use a pure action, the row player matches it and gets 1: the pure minmax value is 1. If the column player mixes with probability $q$ on heads, the row player gets $2q-1$ from heads and $1-2q$ from tails; the maximum is $|2q-1|$, smallest at $q=\tfrac12$, where it is 0. The mixed minmax value is 0, and it is her payoff in the unique equilibrium, in which both mix evenly.

**E10.3.** (a) (0, 5) is the payoff of the pure profile (C, D), so it is feasible. Player 1 gets 0, below her minmax value 1: she would do better by defecting.

(b) (2, 2) is feasible: it is the average of (1, 1) and (3, 3). (4, 4) is not: every pure profile has payoff sum 6, 5, 5 or 2, so every convex combination has sum at most 6, while $4+4=8$.

(c) Player 2 defecting holds player 1 to 1; together with player 1 cooperating, the profile (C, D) does so, since player 1's best reply to D is worth 1. But (C, D) is not a Nash equilibrium, because player 1 gains by switching to D. A minmax profile need not be an equilibrium.

**E10.4.** (a) Any pure pair is either matching, (H, T) or (T, H), and player 3 picks the action that pays 1 against it. The pure minmax value is 1.

(b) With independent mixtures $p$ and $q$ on H, write $a=pq$ and $b=(1-p)(1-q)$ for the two matching profiles, so $m=a+b$, $h=p(1-q)$ and $k=(1-p)q$. The key identity is $hk=p(1-p)\,q(1-q)=ab$. Let $v=\max(m,h,k)$ and $s=h+k=1-m\ge1-v$. Since $ab\le(a+b)^2/4$, we get $hk\le(1-s)^2/4$. On the other hand $h(s-h)$ is concave in $h$, and $h$ and $s-h$ both lie in $[s-v,v]$, so $hk\ge v(s-v)$. Hence $v(s-v)\le(1-s)^2/4$. The right side minus the left side decreases in $s$, so the inequality must already hold at $s=1-v$:

$$
v(1-2v)\le\frac{v^2}4,\qquad\text{that is,}\qquad v\Bigl(\frac{9v}4-1\Bigr)\ge0,
$$

so $v\ge\tfrac49$. The pair $p=\tfrac23$, $q=\tfrac13$ attains it: $m=\tfrac29+\tfrac29=\tfrac49$, $h=\tfrac49$ and $k=\tfrac19$. The independent minmax value is $\tfrac49$.

(c) Let $m$ be the probability that players 1 and 2 match, and $h$ and $k$ the probabilities of (H, T) and (T, H). Player 3 gets $\max(m,h,k)$. Since $m+h+k=1$, the maximum is at least $\tfrac13$, and the lottery with $m=h=k=\tfrac13$ (for example $\tfrac16$ each on (H, H) and (T, T)) attains it. The correlated minmax value is $\tfrac13$. For comparison, $p=q=\tfrac12$ gives $\tfrac12$. So pure, independent and correlated minmax values are $1>\tfrac49>\tfrac13$, and a statement about "the minmax value" must say which one it means.

## Week 11

**E11.1.** A one-period test changes one period's choice from 0 to 1 and then returns to "always 0". The resulting stream has exactly one 1, finitely many, so the payoff stays 0: no gain. Yet "always 1" gives payoff 1. The failing hypothesis is continuity at infinity: two streams that agree for any number of initial periods can have payoffs 0 and 1, so no bound like $2M\delta^n$ holds. This payoff is not a discounted sum of bounded stage payoffs.

**E11.2.** Take any history and any player. Under the profile, the other player defects now and in every later period, whatever happens. A one-period change to C gives the deviator 0 instead of 1 now, and leaves the continuation (D, D) forever, worth 1, unchanged. So the test passes at every history, for every $\delta$, and by the one-shot deviation principle the profile is subgame perfect.

**E11.3.** (a) The proof replaces an arbitrary profitable deviation by one that returns to the strategy after $n$ periods, losing at most $2M\delta^n$. For this to be small one needs $\delta^n\to0$, that is $\delta<1$. The rest of the proof undoes the finitely many changes one period at a time, starting from the last; there one uses that every change at a single history, followed by the strategy, is a one-period deviation.

(b) With a public lottery, a history includes the lottery draws, and a deviation may depend on them, so the period in which a deviator first departs from the profile is random. The one-period test must hold after every realized draw, not on average over draws. Week 13 avoids a general stochastic principle by a direct argument: before the first departure, the deviator's payoffs are those of conforming; at it, she gains at most $d_i(b)-u_i(b)$; afterward, she gets at most $e_i$ per period in expectation. Summing over the random departure time preserves each inequality.

## Week 12

**E12.1.**

1. The state after a history is computed by folding the transition over it from the oldest period: start cooperative; stay cooperative after (C, C) in the cooperative state; otherwise move to punishment, where the state stays. By induction on the length of the history, the state is cooperative exactly when every period was (C, C): the pristine histories.

2. When both follow grim trigger from the cooperative state, every period is (C, C), and the folded state stays cooperative. The stream is 3, 3, …, worth 3. From the punishment state every period is (D, D), worth 1. These are the actual normalized values of the generated streams, equal to the stated automaton values.

3. In the cooperative state, defecting for one period gives 5 now and moves to punishment, worth 1 from the next period on: $(1-\delta)\cdot5+\delta\cdot1\le3$, that is $5-4\delta\le3$, or $\delta\ge\tfrac12$. Cooperating, the prescribed action, trivially passes. In the punishment state the opponent defects; cooperating for one period gives 0 now and the state remains punishment, so $(1-\delta)\cdot0+\delta\cdot1\le1$, true for all $\delta\le1$.

4. By the one-shot deviation principle, grim trigger is subgame perfect for $0\le\delta<1$ exactly when $\delta\ge\tfrac12$. At $\delta=\tfrac12$ the deviator is indifferent: both sides equal 3. At $\delta=\tfrac14$, defecting forever from the cooperative state, which against grim trigger is the same as defecting once and then following the punishment, is worth $\tfrac34\cdot5+\tfrac14\cdot1=4>3$.

**E12.2.** Write a state as (my previous action, opponent's previous action). Under tit-for-tat I play the opponent's previous action and she plays mine.

In state (C, C) the play stays (C, C), worth 3. If I defect, the play becomes (D, C), (C, D), (D, C), …, so my stream is 5, 0, 5, 0, …, worth $\tfrac5{1+\delta}$. The test $3\ge\tfrac5{1+\delta}$ holds exactly when $\delta\ge\tfrac23$.

In state (C, D) I am to defect and she to cooperate: the play is (D, C), (C, D), …, worth $\tfrac5{1+\delta}$. If instead I cooperate, the play becomes (C, C) forever, worth 3. The test holds exactly when $\delta\le\tfrac23$.

In state (D, C) I am to cooperate and she to defect: my stream is 0, 5, 0, 5, …, worth $\tfrac{5\delta}{1+\delta}$. If I defect, the play becomes (D, D) forever, worth 1. The test holds exactly when $\delta\ge\tfrac14$.

In state (D, D) the play stays (D, D), worth 1. If I cooperate, my stream is 0, 5, 0, 5, …, worth $\tfrac{5\delta}{1+\delta}$. The test holds exactly when $\delta\le\tfrac14$.

Subgame perfection needs all four tests at every reachable state, and every state is the state after some history. The tests require $\delta\ge\tfrac23$ and $\delta\le\tfrac14$ simultaneously, which is impossible. Tit-for-tat is never subgame perfect in this game.

**E12.3.** (a) After (D, C), (C, C), (C, C), the first period moved the state to punishment, and punishment is absorbing: grim trigger prescribes D for both players, and the value from there is the punishment value 1. After (D, D) the state also moves to punishment. A hundred periods of (C, C) leave it there, so both players still defect and each continuation value is 1. Later cooperation, even by both players, does not restore the cooperative state.

(b) Against "always cooperate", both grim trigger and "always cooperate" generate (C, C) forever. But a player facing "always cooperate" can defect in every period and get 5 every period, worth 5, more than 3. So "always cooperate" is not a Nash equilibrium for any $\delta$. A profile is a plan for every history; the play is only what happens on one path.

## Week 13

**E13.1.**

1. $x=\tfrac34(3,3)+\tfrac14(5,0)=(\tfrac72,\tfrac94)$. Both coordinates exceed $e=(1,1)$.

2. At the recommendation (C, C), player 1 gains $5-3=2$ by defecting: $(1-\delta)\cdot2\le\delta(\tfrac72-1)$, that is $\delta\ge\tfrac4{9}$. Player 2 also gains 2: $(1-\delta)\cdot2\le\delta(\tfrac94-1)$, that is $\delta\ge\tfrac8{13}$. At the recommendation (D, C), player 1 already plays her best reply, so her gain is 0 and the inequality holds for every $\delta$. Player 2 gets 0 and could get 1 by defecting: $(1-\delta)\cdot1\le\delta\cdot\tfrac54$, that is $\delta\ge\tfrac49$.

3. $\delta_0=\max(\tfrac49,\tfrac8{13},\tfrac49)=\tfrac8{13}$, set by player 2 at the recommendation (C, C), not at the recommendation that pays her 0. For every $\delta\ge\tfrac8{13}$ the profile is subgame perfect with value exactly $(\tfrac72,\tfrac94)$; the theorem's open condition $\delta_0<\delta<1$ is covered, and here the endpoint works too.

4. At $\delta=\tfrac12$, after the recommendation (C, C), player 2 defects: she gets $\tfrac12\cdot5+\tfrac12\cdot1=3$ instead of $\tfrac12\cdot3+\tfrac12\cdot\tfrac94=\tfrac{21}8$. Player 1 still conforms at $\delta=\tfrac12$, since $\tfrac12\ge\tfrac49$.

5. No. At the weight-zero recommendation (C, D) player 1 gains 1 by defecting, which needs $(1-\delta)\le\tfrac52\delta$, that is $\delta\ge\tfrac27$; player 2 already plays her best reply there. At (D, D) nobody gains. The threshold stays $\tfrac8{13}$.

**Why the construction works against every deviation.** Fix player $i$ and any strategy for her; it may depend on the lottery draws and on her own past actions. Let $\tau$ be the first period in which she does not play the recommendation; it is random, and possibly never. Before $\tau$, every period is identical to conforming. In period $\tau$, with recommendation $b$, she gets at most $d_i(b)$ instead of $u_i(b)$. From period $\tau+1$ on, the others play $\sigma^*_{-i}$ forever, independently of her actions, so each period gives her at most $\max_{a_i}u_i(a_i,\sigma^*_{-i})=e_i$ in expectation, against $x_i$ for conforming. Conditional on reaching $\tau$ with recommendation $b$, her loss from the deviation, relative to conforming, is at least $\delta^\tau\bigl[\delta(x_i-e_i)-(1-\delta)(d_i(b)-u_i(b))\bigr]$, which is nonnegative by the incentive inequality. Taking expectations over $\tau$ and the draws, the deviation does not gain. The same argument from any later history covers every subgame in the cooperative phase. In the punishment phase every period is the stage equilibrium whatever happens, so no deviation gains there.

**E13.2.**

1. For player 2, R pays strictly more than L (5 > 4 and 2 > 1) and than X (5 > 0 and 2 > 0), so she plays R in every equilibrium; against R, player 1 plays D (2 > 1). The unique equilibrium is (D, R), with $e=(2,2)$.

2. Player 2 can hold player 1 to $\max(0,0)=0$ by playing X: player 1's minmax value is 0. Player 1 cooperating with probability $p$ gives player 2 $1+3p$ from L, $2+3p$ from R and 0 from X; the minimum over $p$ of the maximum is 2, at $p=0$. Player 2's minmax value is 2, equal to her equilibrium payoff.

3. $x=\tfrac12(4,4)+\tfrac12(5,1)=(\tfrac92,\tfrac52)$. At (U, L), player 1 gains $5-4=1$ by switching to D: $(1-\delta)\le\delta(\tfrac92-2)$, that is $\delta\ge\tfrac27$. Player 2 gains $5-4=1$ by switching to R: $(1-\delta)\le\delta\cdot\tfrac12$, that is $\delta\ge\tfrac23$. At (D, L), player 1 gains 0, and player 2 gains $2-1=1$ by switching to R, giving again $\delta\ge\tfrac23$. The threshold is $\delta_0=\tfrac23$.

4. Using player 1's minmax value 0 instead of $e_1=2$ would give $(1-\delta)\le\tfrac92\delta$, that is $\delta\ge\tfrac2{11}$, smaller than the correct $\tfrac27$. But Nash reversion punishes with (D, R), which gives player 1 2, not 0: at $\delta=\tfrac14$, between $\tfrac2{11}$ and $\tfrac27$, player 1 gains by deviating at (U, L). Holding her to 0 would require player 2 to play X forever, which is not a stage equilibrium, so this theorem cannot use it.

5. Every pure profile is now a possible draw, and the inequality must hold at each. At the weight-zero recommendation (U, X), player 2 gets 0 and could get 5 by playing R: $(1-\delta)\cdot5\le\tfrac12\delta$, that is $\delta\ge\tfrac{10}{11}$. At (D, X) she gains 2, needing $\delta\ge\tfrac45$; at (U, R) and (D, R) she gains nothing; player 1's largest requirement is $\tfrac27$, at (U, L) and (U, R). The threshold rises from $\tfrac23$ to $\tfrac{10}{11}$. Both numbers are correct, for different lottery outcome sets: $\tfrac23$ with the two recommendations of part 3, and $\tfrac{10}{11}$ when every pure profile is an outcome.

**E13.3.**

1. Let the opponent go straight with probability $g$. Swerving gives $3(1-g)+g=3-2g$ and going straight gives $4(1-g)$. They are equal at $g=\tfrac12$, so the mixed equilibrium has each player go straight with probability $\tfrac12$, with payoff 2 each.

2. At (S, S), a player gains $4-3=1$ by going straight: $(1-\delta)\cdot1\le\delta(3-2)$, that is $\delta\ge\tfrac12$. If every pure profile were a lottery outcome, the weight-zero recommendation (G, G) would also need $\delta\ge\tfrac12$ (each player gains 1 by swerving), and at (S, G) and (G, S) nobody gains, so the threshold would stay $\tfrac12$. In punishment each player mixes evenly every period, drawing privately and independently; against that mixture every action gives 2, so nothing gains.

3. During punishment, the strategies prescribe the same mixture after every history, so they never react to realized actions. A player's own realized draw is a sample from her prescribed mixture; whether her opponents' realized actions "match" their mixtures is not an event anyone could detect, and no prescription depends on it.

4. No for the fresh fair coin. Its target is $x=\tfrac12(3,3)+\tfrac12(4,1)=(\tfrac72,2)$. After (S, S), player 2 gains 1 immediately by going straight, and the continuation payoff is 2 whether the players return to the lottery or switch to punishment. The normalized gain is $1-\delta>0$ for every $0\le\delta<1$. After (G, S) the same switch would give 0 instead of 1 and is not profitable.

**Why this does not rule out the target (worked).** At $\delta=1/2$, prescribe (G, S) once, then (S, S) forever; after any deviation switch permanently to the same mixed equilibrium. The initial normalized payoff is $\tfrac12(4,1)+\tfrac12(3,3)=(7/2,2)$. In the first period each prescribed action is already a stage best reply and conformity leads to 3 rather than 2. In the (S, S) phase, deviating gives $\tfrac12\cdot4+\tfrac12\cdot2=3$, exactly the payoff from conforming. No deviation in punishment beats 2 against the opponent’s half mixture. These checks cover every phase, so no one-period deviation gains; the discounted one-shot principle then gives subgame perfection. The difference is the continuation after compliance: a fixed (S, S) here instead of a new coin draw.

**E13.4.** (a) A deterministic cycle of profiles gives a fixed sequence of payoffs; its normalized value depends on $\delta$ and on the phase, so it does not give exactly $x$ for every $\delta$ above a threshold, and continuation values differ from period to period, changing the incentive inequalities. The theorem's lottery is drawn afresh each period, so every cooperative continuation is worth exactly $x$. (b) The incentive inequality must hold after each realized recommendation; a player may face a recommendation that is bad for her, and an average over recommendations hides that. Assuming implementability skips the construction and the proof. (c) Grim trigger is one profile in one game with a pure target; the theorem covers every finite game, every fixed stage equilibrium, mixed ones included, and every feasible target above it.

**E13.5.**

1. The target is $\tfrac12(3,3)+\tfrac12(0,5)=(\tfrac32,4)$, and both coordinates exceed the stage-equilibrium payoff $(1,1)$.

2. Player 1 after heads gains $5-3=2$ by defecting: $(1-\delta)\cdot2\le\delta(\tfrac32-1)$, that is $\delta\ge\tfrac45$. Player 1 after tails gets 0 and could get 1: $(1-\delta)\le\tfrac12\delta$, that is $\delta\ge\tfrac23$. Player 2 after heads gains 2: $(1-\delta)\cdot2\le3\delta$, that is $\delta\ge\tfrac25$; after tails she already plays her best reply. The profile is subgame perfect exactly when $\delta\ge\tfrac45$, and the binding constraint is player 1 after heads.

3. Averaged over the coin, player 1's largest one-period gain is $\tfrac12\cdot2+\tfrac12\cdot1=\tfrac32$, and $(1-\tfrac34)\cdot\tfrac32=\tfrac38\le\tfrac34\cdot\tfrac12=\tfrac38$: the averaged test passes. After heads, $(1-\tfrac34)\cdot2=\tfrac12>\tfrac38$, so player 1 defects after heads and the profile is not subgame perfect at $\delta=\tfrac34$. Incentives must be checked after each realized recommendation.

## Week 14

**E14.1.** By the grim-trigger theorem, grim trigger is subgame perfect for $0\le\delta<1$ exactly when $\delta\ge\tfrac12$. At $\delta=0$ it fails: defecting is worth $5-4\cdot0=5>3$. At $\delta=\tfrac14$ it fails: $5-1=4>3$. At $\delta=\tfrac12$ it holds, with equality $5-2=3$. At $\delta=\tfrac34$ it holds: $5-3=2<3$.

**E14.2.** The history (D, C), (C, C) contains a defection, so it is not pristine. Grim trigger prescribes cooperation exactly at pristine histories, so it prescribes defection for both players here (`MathlibExt.GameTheory.GrimTriggerEquilibrium.grim_apply_eq_true_iff`; the last (C, C) does not restore cooperation, by `MathlibExt.GameTheory.GrimTriggerEquilibrium.state_append_of_eq_punish`). Its state is punishment, so its value at $\delta=\tfrac34$, as at every $\delta$ in $[0,1)$, is the punishment payoff 1 (`MathlibExt.GameTheory.GrimTriggerEquilibrium.value_grim`).

**E14.3.** Every subgame perfect equilibrium has both players defect after every history of fewer than seven rounds, reached or not, and "always defect" is one. In Atlas these are `MathlibExt.GameTheory.RepeatedPrisonersDilemma.Payoffs.classic_isSubgamePerfect_iff` and `MathlibExt.GameTheory.RepeatedPrisonersDilemma.Payoffs.classic_exists_isSubgamePerfect`, for every horizon.

**E14.4.** With $T=6$, the cooperative-state test is $(1-\delta)\cdot6+\delta\le3$, that is $6-5\delta\le3$, or $\delta\ge\tfrac35$, which is $\tfrac{T-R}{T-P}=\tfrac{6-3}{6-1}$. The punishment test is unchanged. At $\delta=0.59$: $6-2.95=3.05>3$, so it fails. At $\delta=0.6$: $6-3=3$, so it holds, with equality.

**E14.5.**

1. The histories (C, C) and (C, D), each of one period, produce the same signal, "the first player cooperated". Grim trigger's state is cooperative after the first history and punishment after the second, so it prescribes C after the first and D after the second. A strategy that depends only on the public signal history prescribes the same action after both, so it cannot prescribe grim trigger's actions. The first player (indexed by `0` in Lean) also knows her own action privately, but here that is the signal itself, and it says nothing about the second player's action.

2. Each period's signal is "yes" exactly when the profile was (C, C). The grim-trigger state after a history is cooperative exactly when every past profile was (C, C), that is, when every past signal was "yes". So "cooperate while every past signal was yes" depends only on the signals and prescribes grim trigger's actions after every history.

3. The signal of (C, C) is "equal", while (C, D) and (D, C) give "unequal": unilateral defections are detected. But (D, D) also gives "equal". The one-period histories (C, C) and (D, D) have the same signal history and different grim-trigger states, so, as in part 1, no strategy depending only on the signals prescribes grim trigger's actions.

4. Among deterministic public signals of the joint action, a strategy depending only on the signals can prescribe grim trigger's actions exactly when the signal of (C, C) differs from the signal of every other profile, including (D, D). If some profile $b\neq$ (C, C) has the same signal as (C, C), the one-period histories (C, C) and $b$ have the same signal history and different grim-trigger states, so no such strategy exists. If no other profile gives the signal of (C, C), then "cooperate while every past signal was the signal of (C, C)" works, as in part 2. This characterizes which signals can reproduce grim trigger's actions, not whether grim trigger is an equilibrium under that monitoring.

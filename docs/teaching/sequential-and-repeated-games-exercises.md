# Sequential-move and repeated games: exercise dossier

These are the exercises of the [course guide](sequential-and-repeated-games.md). Fully worked answers are in [the solutions](sequential-and-repeated-games-solutions.md). Each week has a guided calculation (.1), a transfer exercise (.2) and a boundary exercise (.3), which shows where a theorem stops applying; some weeks add further exercises. Exercises marked *optional* go beyond the course's core results and may be skipped.

Every exercise ends with a *Check* line that gives one label. **Lean-checked** names the declarations that check exactly that example, with the same game and numbers; examples written as unnamed Lean `example`s are cited by their repository file. **Worked arithmetic** means the answer is checked by hand only; a *Lean companion* on a different game may be named for comparison, and it does not check the exercise's own numbers. Unless an exercise says otherwise, the prisoner's dilemma has the payoffs below, with C for cooperate and D for defect. Each cell lists the row player's payoff first.

| | C | D |
| --- | --- | --- |
| **C** | 3, 3 | 0, 5 |
| **D** | 5, 0 | 1, 1 |

In the notation of the Atlas grim-trigger pages these are temptation $T=5$, reward $R=3$, punishment $P=1$ and sucker payoff $S=0$. A discount factor $\delta$ satisfies $0\le\delta<1$, and the value of a payoff stream $u_0,u_1,\dots$ is its normalized discounted sum $(1-\delta)\sum_t\delta^t u_t$.

## Week 1. Histories, timing and chance

**E1.1 (guided).** A coin lands heads (H) with probability 1/3 and tails (T) with probability 2/3. A player who does not see the coin chooses Left (L) or Right (R). She is paid 3 at (H, L), 1 at (T, R) and 0 otherwise. She chooses Left with probability $p$.

1. List the terminal histories and the probability of each.
2. Check that the probabilities sum to 1.
3. Compute her expected payoff as a function of $p$, and the $p$ that maximizes it.

*Check.* Worked arithmetic. Lean companion: the fair hidden-coin examples in `MathlibExtTest/GameTheory/ExtensiveFormPerfectInfoTests.lean`.

**E1.2 (transfer).** Chance rolls a three-faced die with probabilities 1/2, 1/2 and 0. After face 1 the game ends with payoff 2; after face 2 the player chooses a or b, paid 1 and 0; after face 3 she chooses a or b, paid 0 and 5. How many terminal histories are there? What is the expected payoff of choosing a at both decisions, and of choosing a after face 2 and b after face 3? Why should the face of probability 0 stay in the tree?

*Check.* Worked arithmetic.

**E1.3 (boundary).** In E1.1, the histories (H, R) and (T, L) both pay 0. Give two reasons why a model must treat them as different outcomes.

*Check.* Lean-checked: `MathlibExt.GameTheory.ExtensiveFormGame.leafOccurrence_injective` (distinct terminal histories are distinct occurrences, whatever their payoffs).

## Week 2. Information partitions and complete contingent plans

**E2.1 (guided).** A state is drawn: one or two. A player then chooses Up or Down.

1. If she cannot see the state, how many information sets does she have, and how many pure strategies?
2. If she can see it, answer the same two questions.
3. In case 2, write each pure strategy as a function from information sets to actions.

*Check.* Parts 1 and 2 Lean-checked: the plan-counting examples in `MathlibExtTest/GameTheory/ExtensiveFormSubgameTests.lean` (one shared binary cell, two plans; two split binary cells, four). Part 3: worked.

**E2.2 (transfer).** (a) A player has three information sets with 2, 3 and 2 actions. How many pure strategies does she have? (b) In the entry game of Week 4, how many pure strategies does each player have? (c) In the stone-removal game E4.4 with five stones, player 1 moves at six histories, two of which leave her only one move. How many pure strategies does she have?

*Check.* Worked arithmetic.

**E2.3 (boundary).** In case 1 of E2.1, a student proposes the plan "Up in state one, Down in state two". Explain why this is not a strategy. If payoffs are 1 for (one, Up), 1 for (two, Down) and 0 otherwise, what payoff would the illegal plan "earn", and what is the best payoff the player can actually guarantee? Give it with and without randomization, for a uniform prior on the state.

*Check.* Worked arithmetic.

## Week 3. What counts as a subgame

The game of this week: player 1 chooses Out, which ends the game with payoffs (1, 3), or In. After In, player 1 chooses a or b and player 2, who sees In but not player 1's second choice, chooses c or d. Payoffs: (a, c) gives (3, 1), (b, d) gives (1, 3), and the other two pairs give (0, 0).

**E3.1 (guided).**

1. Which histories are roots of subgames?
2. Find all Nash equilibria of the simultaneous game after In, including the mixed one, and their payoffs.
3. Find every subgame perfect equilibrium of the whole game.

*Check.* Worked arithmetic; this game has no Lean model.

**E3.2 (transfer).** Show that the profile in which player 1 chooses Out and would choose a after In, while player 2 chooses d, is a Nash equilibrium of the whole game but not subgame perfect.

*Check.* Worked arithmetic.

**E3.3 (boundary).** Consider the subtree that starts at player 2's node after (In, a). Why is it not a subgame? If player 2’s plan says to play c at the shared information set, what does it prescribe there? Could player 2 choose actions independently at (In, a) and (In, b)?

*Check.* Worked reasoning. Lean companions on different trees: `MathlibExt.GameTheory.ExtensiveFormGame.IsSubgameRoot` and the examples in `MathlibExtTest/GameTheory/ExtensiveFormSubgameTests.lean` (a decision after a hidden chance move whose cell spans both states is not a subgame root).

**E3.4 (transfer).** In the entry game of Week 4, write down two profiles that lead to the same terminal history but differ at a history off the path. Is either profile subgame perfect? Is either a Nash equilibrium?

*Check.* Lean-checked, with the payoffs of Week 4: `PerfectInfoDeterminacyTests.outFight_isNash`, `PerfectInfoDeterminacyTests.outFight_not_isSubgamePerfect`, `PerfectInfoDeterminacyTests.outAccommodate_not_isNash`, `PerfectInfoDeterminacyTests.inAccommodate_isBackwardInduction`.

## Week 4. Backward induction and determinacy

The entry game: an entrant chooses Out, which ends the game with payoffs (1, 3) to entrant and incumbent, or In. After In the incumbent chooses Fight, giving (0, 0), or Accommodate, giving (2, 1).

**E4.1 (guided).**

1. Run backward induction.
2. Write the strategic form and find its pure Nash equilibria.
3. Explain why (Out, Fight) is a Nash equilibrium but not subgame perfect.

*Check.* Lean-checked: `PerfectInfoDeterminacyTests.inAccommodate_isBackwardInduction`, `PerfectInfoDeterminacyTests.outFight_isNash`, `PerfectInfoDeterminacyTests.outFight_not_isSubgamePerfect`, `PerfectInfoDeterminacyTests.outAccommodate_not_isNash`. The second Nash equilibrium (In, Accommodate) follows from `MathlibExt.GameTheory.PerfectInfoGame.Profile.IsBackwardInduction.isNash`.

**E4.2 (transfer).** After In, chance chooses High demand or Low demand, each with probability 1/2, and the incumbent sees it before choosing. In High demand, Fight gives (0, 0) and Accommodate (3, 2); in Low demand, Fight gives (0, 1) and Accommodate (−1, 0). Out still gives (1, 3). Solve by backward induction.

*Check.* Worked arithmetic.

**E4.3 (boundary).** In the entry game, change Fight to (0, 1), so the incumbent is indifferent. Find all backward-induction profiles and their outcomes. What does this say about uniqueness?

*Check.* Worked arithmetic.

**E4.4 (Zermelo).** A pile has five stones. Players alternate, player 1 first; each turn removes one or two stones; whoever takes the last stone wins.

1. Show that this is an alternating win-lose tree and state what Zermelo's theorem guarantees.
2. Find the winner by backward induction, using the positions 0, 1, …, 5.
3. Find all of the winner's winning pure strategies. Why are there four?
4. Prove that two players cannot both have winning strategies in any alternating win-lose tree.

*Check.* Partly Lean-checked. Parts 1–3: worked arithmetic. Part 4: `MathlibExt.GameTheory.PerfectInfoGame.eq_of_isWinningStrategy`; existence and uniqueness of the winning player: `MathlibExt.GameTheory.PerfectInfoGame.exists_winning_strategy`, `MathlibExt.GameTheory.PerfectInfoGame.existsUnique_isWinningStrategy`.

**E4.6 (tied winning moves).** Again five stones, but each turn removes one or three stones. Show that player 1 wins, that both of her first moves win, and that backward induction therefore has several profiles. Do they all reach the same terminal history? Do they all give the same payoffs?

*Check.* Worked arithmetic. Lean companion, a one-move tree whose two moves both win: `PerfectInfoDeterminacyTests.tied_isWinningStrategy`.

**E4.5 (proof).** Prove by induction on the tree that every backward-induction profile is subgame perfect, and that one exists when every decision node has finitely many, at least one, actions.

*Check.* Lean-checked: `MathlibExt.GameTheory.PerfectInfoGame.Profile.IsBackwardInduction.isSubgamePerfect`, `MathlibExt.GameTheory.PerfectInfoGame.Profile.exists_isBackwardInduction_isSubgamePerfect`.

## Week 5. Remembering one's own play

**E5.1 (guided).** A fair coin is tossed and player 1 does not see it. She chooses U or D at an information set containing both coin outcomes. After D the game ends. After U she moves again, choosing x or y at an information set containing (H, U) and (T, U).

1. Write her personal record at each of her decision histories.
2. Does she have perfect recall?
3. Now suppose D does not end the game, and her second information set contains (H, U) and (T, D). Recompute the records and decide.

*Check.* Worked arithmetic. Lean companion, a hidden coin followed by a single decision: `MathlibExtTest.GameTheory.ExtensiveFormGame.Kuhn.hiddenCoin_trace_eq`, `MathlibExtTest.GameTheory.ExtensiveFormGame.Kuhn.hiddenCoin_perfectRecall`.

**E5.2 (transfer).** Player 1 chooses L or R. Player 2, who does not see that choice, chooses l or r. Player 1 then moves at one of two information sets, {(L, l), (L, r)} or {(R, l), (R, r)}.

1. Decide perfect recall for each player.
2. Replace player 1's two last information sets by {(L, l), (R, l)} and {(L, r), (R, r)}: she now sees player 2's move but not her own. Decide again.

*Check.* Worked reasoning. Lean companion, a player who chooses and then chooses again at a set containing both of her first choices: `MathlibExtTest.GameTheory.ExtensiveFormGame.Kuhn.not_forgetful_perfectRecall`.

**E5.3 (boundary).** (a) A driver must exit at the second of two identical junctions; at each junction she can Exit or Continue, and she cannot tell the junctions apart. Write her records at the two junctions and show that perfect recall fails. (b) Prove that under perfect recall no path passes twice through the same information set of the same player.

*Check.* Lean-checked: (a) by `MathlibExtTest.GameTheory.ExtensiveFormGame.Kuhn.not_absentMinded_perfectRecall`; (b) by `MathlibExt.GameTheory.ExtensiveFormGame.PerfectRecall.nodup_trace`.

## Week 6. Kuhn's realization equivalence

**E6.1 (guided).** Player 1 chooses L or R; after R the game ends. After L, player 2 chooses l or r, and player 1, not seeing that choice, then chooses a or b. Player 1's pure strategies are La, Lb, Ra and Rb. A mixed strategy puts mass 0.3, 0.1, 0.4 and 0.2 on them.

1. Use the conditional formula of the guide to find an equivalent behavior strategy.
2. Check, terminal history by terminal history, that both give the same law against player 2's l and against player 2's r.
3. Convert the behavior strategy back into a mixed strategy by the product rule. Is it the mixed strategy you started with? Is it equivalent?

*Check.* Worked arithmetic; it carries out by hand the two constructions of `MathlibExt.GameTheory.ExtensiveFormGame.kuhn_realizationEquivalence`.

**E6.2 (transfer).** Chance chooses L or R with probability 1/2 each and player 1 sees it. She then chooses A or B, at information set x after L and y after R. Compare (i) a fair lottery between the plans AA and BB, which use the same action at x and y, and (ii) choosing A with probability 1/2 at each set independently.

1. Compute the law of terminal histories under each.
2. Compute the law of complete plans under each.
3. Which law does Kuhn's theorem speak about?

*Check.* Lean-checked: `MathlibExtTest.GameTheory.ExtensiveFormGame.Kuhn.lottery_realizationEquivalent_fairLocal`, `MathlibExtTest.GameTheory.ExtensiveFormGame.Kuhn.lottery_ne_behaviorToMixed`, `MathlibExtTest.GameTheory.ExtensiveFormGame.Kuhn.splitCoin_perfectRecall`.

**E6.3 (boundary).**

1. The driver of E5.3 chooses Exit or Continue at a junction; after Continue she meets a second junction she cannot tell from the first and again chooses Exit or Continue. Under a behavior strategy that continues with probability $p$ at each visit, what mass falls on the history Continue-then-Exit? Evaluate at $p=\tfrac12$. Can a mixed strategy reproduce this law?
2. A player chooses A or B and then, at a later information set containing both histories, A or B again: she has forgotten her own choice. Show that no behavior strategy reproduces the fair lottery between AA and BB.

*Check.* Part 1 at $p=\tfrac12$ Lean-checked: `MathlibExtTest.GameTheory.ExtensiveFormGame.Kuhn.absentMinded_no_mixed_equivalent`; the formula for general $p$ is worked. Part 2 is Lean-checked: the player forgets the first move (`MathlibExtTest.GameTheory.ExtensiveFormGame.Kuhn.not_forgetful_perfectRecall`), and no behavior strategy induces the same terminal-history distribution as the fair lottery between AA and BB (`MathlibExtTest.GameTheory.ExtensiveFormGame.Kuhn.not_exists_behavior_forgetful_lottery`).

## Week 7. Beliefs and signaling

**E7.1 (guided).** A sender is of type H with probability 1/3 and type L with probability 2/3. A test passes with probability 3/4 for type H and 1/4 for type L.

1. Compute the evidence for a pass and the posterior probability of H after a pass.
2. Compute the posterior after a failure, and check the law of total probability.
3. A receiver's information set contains the two histories (H, pass) and (L, pass). Give the belief on them, in the division-free form too.
4. Suppose instead that a third outcome, "void", occurs with probability 0 for both types. What does Bayes' rule say after void? What does the Atlas finite update return there, and why is that not a belief?

*Check.* Partly Lean-checked: `MathlibExtTest.GameTheory.SignalingBeliefs.exercise_posterior`, `MathlibExtTest.GameTheory.SignalingBeliefs.isBayesConsistentAt_a_iff`, `MathlibExtTest.GameTheory.SignalingBeliefs.isBayesConsistentAt_b_iff`, `MathlibExtTest.GameTheory.SignalingBeliefs.mass_identity_high_a`, `MathlibExtTest.GameTheory.SignalingBeliefs.not_existsUnique_belief_z`, `MathlibExtTest.GameTheory.SignalingBeliefs.not_isBelief_finitePosterior_z`; there the pass is message a, the failure message b and void message z. The law-of-total-probability check in part 2 is worked.

**E7.2 (transfer, Spence; optional).** Workers have productivity 2 (type H, probability 1/3) or 1 (type L). Each chooses education 0 or 1; education 1 costs $c_H$ to type H and $c_L$ to type L, with $0<c_H<c_L$. Employers see education only and pay the wage $1+\mu$, where $\mu$ is the probability they assign to type H. A worker's payoff is wage minus cost.

1. For which costs is "H educates, L does not" an equilibrium?
2. Show that "L educates, H does not" is never an equilibrium.
3. For which beliefs after education 1 is pooling on education 0 an equilibrium?
4. For which costs is pooling on education 1 an equilibrium with some belief after education 0? With the most pessimistic belief?

*Check.* Worked arithmetic.

**E7.3 (boundary, beer–quiche).** A sender is weak with probability 1/10 and strong with probability 9/10. She chooses beer or quiche; the receiver sees the breakfast and chooses whether to duel. The sender gets 1 for her preferred breakfast (beer if strong, quiche if weak) plus 2 if there is no duel. The receiver gets 1 if she duels a weak sender or declines to duel a strong one, and 0 otherwise.

1. Give the receiver's best reply as a function of her belief $\mu$ that the sender is weak.
2. Find all equilibria in which both types drink beer: the belief after quiche and the duel probability after quiche.
3. Do the same for pooling on quiche.
4. Show that there is no separating equilibrium.
5. Apply the intuitive criterion to both pooling families.
6. In the beer-pooling equilibrium with belief 1 after quiche, show that this belief is a limit of beliefs computed from completely mixed sender strategies.

*Check.* Worked arithmetic. Lean companion for part 6, on the game of E7.5: `MathlibExtTest.GameTheory.SignalingBeliefs.tendsto_finitePosterior_trembleSigma_z`.

**E7.4 (challenge; optional).** Redo E7.3 when the sender is weak with probability 3/5. Show that no pure-strategy equilibrium exists, and verify that the following is an equilibrium: the strong type drinks beer; the weak type drinks beer with probability 2/3; the receiver duels after quiche and duels with probability 1/2 after beer.

*Check.* Worked arithmetic.

**E7.5 (Lean-checked signaling game).** A sender is of type high with probability 1/3 and low with probability 2/3 and sends message a, b or z; the receiver sees only the message and accepts or rejects. If accepted, high gets 3 and low gets 2; each type also pays a message cost: a costs 3 for high and 2 for low, b costs 0 for both, z costs 1 for both. The receiver gets 1 for accepting high, −1 for accepting low and 0 for rejecting. High sends a with probability 3/4 and b with probability 1/4; low sends a with probability 1/4 and b with probability 3/4; nobody sends z. The receiver accepts after a and rejects after b and z.

1. Compute the beliefs after a and after b, and check the receiver's replies.
2. Check that each type is indifferent between a and b and loses by sending z.
3. For which beliefs after z is this assessment a weak perfect Bayesian equilibrium? What goes wrong if the receiver accepts after z?
4. In a second game, type B has prior probability 0, type A has the rest, and both types send message 0, so message 1 is never sent. Show that on-path Bayes consistency allows a belief after message 1 that puts all weight on B, but that every completely mixed sender strategy gives belief 1 on A after message 1.

*Check.* Lean-checked: `MathlibExtTest.GameTheory.SignalingBeliefs.receiver_a`, `MathlibExtTest.GameTheory.SignalingBeliefs.receiver_b`, `MathlibExtTest.GameTheory.SignalingBeliefs.high_indifferent`, `MathlibExtTest.GameTheory.SignalingBeliefs.low_indifferent`, `MathlibExtTest.GameTheory.SignalingBeliefs.deviation_z_loses`, `MathlibExtTest.GameTheory.SignalingBeliefs.isWeakPBE_iff`, `MathlibExtTest.GameTheory.SignalingBeliefs.not_isWeakPBE_accept_z`, `MathlibExtTest.GameTheory.SignalingBeliefs.zeroPrior_offPath_full_weight`, `MathlibExtTest.GameTheory.SignalingBeliefs.zeroPrior_completelyMixed_posterior`.

## Week 8. Finite repetition

**E8.1 (guided).** The prisoner's dilemma is played three times, with all past profiles observed and payoffs summed.

1. After any history of two rounds, express each player's last-round payoff as the past payoff plus the stage payoff of the prescribed actions. Why is Nash equilibrium at this history equivalent to Nash equilibrium of those actions in the stage game, even though the subgame strategies are full contingent plans?
2. Prove by induction on the number of rounds remaining that every subgame perfect equilibrium has both players defect after every nonterminal history.
3. Show that "always defect" is subgame perfect, so the statement is not vacuous.
4. Show that "cooperate in round 1, then always defect" is not subgame perfect.

*Check.* Lean-checked: part 1’s payoff identity by `MathlibExt.GameTheory.FiniteRepetition.subgame_payoff_of_length_succ` and its Nash equivalence by `MathlibExt.GameTheory.FiniteRepetition.subgame_isNash_iff_of_length_succ`; parts 2–4 by `MathlibExt.GameTheory.RepeatedPrisonersDilemma.Payoffs.classic_isSubgamePerfect_iff` (part 4 is its instance at the empty history); part 3 also by `MathlibExtTest.GameTheory.FiniteRepeatedPrisonersDilemma.test_alwaysDefect_spe_three`.

**E8.2 (transfer).** The stage game below has actions C, D and R.

| | C | D | R |
| --- | --- | --- | --- |
| **C** | 4, 4 | 0, 5 | 0, 0 |
| **D** | 5, 0 | 1, 1 | 0, 0 |
| **R** | 0, 0 | 0, 0 | 3, 3 |

1. Find its pure Nash equilibria.
2. It is played twice, with second-period payoffs weighted by $\delta$. The profile: play C in period 1; in period 2 play R if period 1 was (C, C), and D otherwise. For which $\delta$ is it subgame perfect?

*Check.* Worked arithmetic. Lean companion, a two-action coordination game with history-dependent selection: `MathlibExtTest.GameTheory.FiniteRepetition.test_select_spe`, `MathlibExtTest.GameTheory.FiniteRepetition.test_select_history_dependent`.

**E8.3 (boundary).** Why does the unraveling argument of E8.1 not apply to E8.2? State the property of the stage game that it uses.

*Check.* Lean-checked: `MathlibExt.GameTheory.FiniteRepetition.isSubgamePerfect_iff_play_eq_of_unique` assumes a unique stage equilibrium, and `MathlibExtTest.GameTheory.FiniteRepetition.test_coord_two_spe` gives two different subgame perfect equilibria when there are two.

**E8.4 (challenge; optional).** Play the game of E8.2 three times with weights 1, $\delta$, $\delta^2$. Play C in periods 1 and 2 while every past profile was (C, C); in period 3 play R if every past profile was (C, C); after any other history play D. Find the exact set of $\delta$ for which this is subgame perfect.

*Check.* Worked arithmetic.

## Week 9. Infinite public histories and discounting

**E9.1 (guided).** Compute the value of (a) the alternating stream 5, 0, 5, 0, …; (b) the stream 0, 5, 0, 5, …; (c) the stream 5, 1, 1, 1, …. Check the Bellman decomposition for (a).

*Check.* Lean-checked: `MathlibExtTest.GameTheory.DiscountedStreamExercises.fiveZero_value`, `MathlibExtTest.GameTheory.DiscountedStreamExercises.zeroFive_value`, `MathlibExtTest.GameTheory.DiscountedStreamExercises.fiveThenOnes_value`, `MathlibExtTest.GameTheory.DiscountedStreamExercises.fiveZero_bellman`. The Bellman identity for repeated-game profiles in general is `MathlibExt.GameTheory.DiscountedRepeatedGame.value_rec`.

**E9.2 (transfer).** Player 1 alternates C, D, C, D, … whatever happens. Player 2 plays tit-for-tat: C first, then player 1's previous action. Derive the realized play by recursion for five periods, and compute both players' values. Evaluate them at $\delta=1/2$.

*Check.* Lean-checked: `MathlibExtTest.GameTheory.DiscountedStreamTitForTat.realized_five`, `MathlibExtTest.GameTheory.DiscountedStreamTitForTat.value_zero`, `MathlibExtTest.GameTheory.DiscountedStreamTitForTat.value_one`, `MathlibExtTest.GameTheory.DiscountedStreamTitForTat.values_at_half`; there the alternating player is indexed by `0` and the tit-for-tat player by `1`.

**E9.3 (boundary).** (a) What is the value of a stream at $\delta=0$? (b) Why is $\delta=1$ excluded? Use the constant stream 3, 3, 3, ….

*Check.* Lean-checked: (a) by `MathlibExtTest.GameTheory.DiscountedStreamExercises.value_at_zero`; (b) by `MathlibExtTest.GameTheory.DiscountedStreamExercises.not_summable_at_one`, `MathlibExtTest.GameTheory.DiscountedStreamExercises.constant_value_and_endpoint`.

**E9.4 (proof).** For $0\le\delta<1$, prove that if $|u_t|\le M$ and $|u'_t|\le M$ for all $t$, and $u_t=u'_t$ for $t<n$, then the two values differ by at most $2M\delta^n$. Show that the bound is attained.

*Check.* Worked proof for arbitrary bounded streams. `MathlibExt.GameTheory.DiscountedRepeatedGame.abs_value_sub_le_of_prefix` checks the bound for payoff streams generated by two policies in one game. The example and its attainment are Lean-checked by `MathlibExtTest.GameTheory.DiscountedStreamExercises.prefix_bound` and `MathlibExtTest.GameTheory.DiscountedStreamExercises.prefix_bound_attained`.

## Week 10. Feasible versus individually rational payoffs

**E10.1 (guided).**

1. Compute each player's minmax value in the prisoner's dilemma, allowing the punisher to mix.
2. Prove that in any stage game, every Nash equilibrium gives each player at least her minmax value.
3. Compare the minmax value with the payoff of mutual cooperation.

*Check.* Lean-checked: part 1 by `MathlibExt.GameTheory.RepeatedPrisonersDilemma.Payoffs.classic_minmaxPayoff`; part 2 by `MathlibExt.GameTheory.StrategicGame.minmaxPayoff_le_of_isMixedNash`; part 3 by `MathlibExtTest.GameTheory.PayoffGeometry.classic_defect_nash_eq_minmax_lt_cooperate`.

**E10.2 (transfer).** In matching pennies, the row player wins 1 from the column player if their coins match and loses 1 otherwise. Compute the row player's pure and mixed minmax values. Which one is her payoff in the unique Nash equilibrium?

*Check.* Partly Lean-checked: the two minmax values by `MathlibExtTest.GameTheory.PayoffGeometry.matchingPennies_pureMinmaxPayoff` and `MathlibExtTest.GameTheory.PayoffGeometry.matchingPennies_minmaxPayoff`; the equilibrium payoff is worked.

**E10.3 (boundary).** (a) Show that (0, 5) is a feasible payoff vector of the prisoner's dilemma but gives player 1 less than her minmax value. (b) Is (2, 2) feasible? Is (4, 4)? (c) Give a profile that holds player 1 to her minmax value but is not a Nash equilibrium.

*Check.* (a) Lean-checked: `MathlibExtTest.GameTheory.PayoffGeometry.classic_sucker_feasible_not_individuallyRational`. (b) and (c): worked. Lean companion for (c), on a different game: `MathlibExtTest.GameTheory.PayoffGeometry.generous_minmaxProfile_not_isNash`.

**E10.4 (challenge; optional).** Players 1 and 2 each choose H or T; player 3 chooses X, Y or Z. Player 3 gets 1 with X if players 1 and 2 match, with Y if they play (H, T), with Z if they play (T, H), and 0 otherwise. Compute player 3's minmax value when players 1 and 2 (a) use pure actions, (b) mix independently, (c) draw a joint lottery.

*Check.* Worked arithmetic. Lean companion, independent versus correlated play in a two-player game: `MathlibExtTest.GameTheory.PayoffGeometry.splitGame_half_not_independent`.

## Week 11. One-period tests versus unrestricted deviations

**E11.1 (guided).** A single player chooses 0 or 1 in every period and receives 1 if she chooses 1 in infinitely many periods, 0 otherwise. Show that "always 0" passes every one-period test, yet it is not optimal. Which hypothesis of the one-shot deviation principle fails?

*Check.* Lean-checked: the tail-payoff example in `MathlibExtTest/GameTheory/DiscountedRepeatedGame.lean` (no change at a single date helps; the all-ones stream does).

**E11.2 (transfer).** Use the one-shot deviation principle to prove that "both players always defect, whatever happened" is subgame perfect in the repeated prisoner's dilemma for every $\delta$.

*Check.* Worked reasoning, applying `MathlibExt.GameTheory.DiscountedRepeatedGame.isSubgamePerfect_iff_oneShot`.

**E11.3 (boundary).** (a) In the proof of the principle, where is $\delta<1$ used? (b) In Week 13, a public lottery is drawn at the start of each cooperative period. What extra care does that need in a proof of subgame perfection?

*Check.* Worked reasoning.

## Week 12. Grim trigger on its actual histories

**E12.1 (guided).** Prove that grim trigger is subgame perfect in the repeated prisoner's dilemma exactly when $\delta\ge1/2$.

1. Define the state after a history and show that it is cooperative exactly at pristine histories.
2. Compute the actual values from each state when both follow grim trigger.
3. Write the one-period test in each state and solve it.
4. Conclude, and give an explicit profitable deviation at $\delta=1/4$.

*Check.* Lean-checked: `MathlibExt.GameTheory.GrimTriggerEquilibrium.state_eq_coop_iff`, `MathlibExt.GameTheory.GrimTriggerEquilibrium.value_grim`, `MathlibExt.GameTheory.GrimTriggerEquilibrium.grim_isSubgamePerfect_iff_half_le`, `MathlibExtTest.GameTheory.GrimTriggerEquilibrium.oneShot_root_iff`, `MathlibExtTest.GameTheory.GrimTriggerEquilibrium.defectForever_profitable`.

**E12.2 (transfer, tit-for-tat; optional).** In tit-for-tat each player cooperates first and then copies the opponent's previous action. Classify histories by the previous profile. For each of the four classes write the one-period test and find the values of $\delta$ that pass it. Show that tit-for-tat is not subgame perfect for any $\delta$.

*Check.* Worked arithmetic.

**E12.3 (boundary).** (a) What does grim trigger prescribe after (D, C), (C, C), (C, C), and what is the value from there? After (D, D) followed by a hundred periods of (C, C)? (b) Show that "always cooperate" generates the same play as grim trigger but is not a Nash equilibrium for any $\delta$.

*Check.* (a) Worked for the two histories in the question. `MathlibExtTest.GameTheory.GrimTriggerEquilibrium.grim_after_dirty` and `MathlibExtTest.GameTheory.GrimTriggerEquilibrium.value_after_dirty` check a different history: (C, D) followed by two rounds of (C, C), then any number of additional cooperative rounds. `MathlibExt.GameTheory.GrimTriggerEquilibrium.state_append_of_eq_punish` gives persistence once punishment has been established. (b) Same play and failure of subgame perfection at $\delta=\tfrac12$ are Lean-checked (`MathlibExtTest.GameTheory.GrimTriggerEquilibrium.historyAt_alwaysCooperate`, `MathlibExtTest.GameTheory.GrimTriggerEquilibrium.not_spe_alwaysCooperate`); that it is not a Nash equilibrium for any $\delta$ is worked.

## Week 13. What the Nash-reversion folk theorem supports

**E13.1 (guided).** In the prisoner's dilemma, a public lottery with two outcomes recommends (C, C) with probability 3/4 and (D, C) with probability 1/4 in every cooperative period; after any deviation from a recommendation both players defect forever.

1. Compute the target $x$ and check that $x_i>e_i$, where $e=(1,1)$ is the stage equilibrium payoff.
2. For each player and each recommendation, write the incentive inequality and solve it for $\delta$.
3. Find the threshold $\delta_0$ and the player and recommendation that set it.
4. Below the threshold, exhibit a profitable deviation.
5. Does the threshold change if all four pure profiles are lottery outcomes, the other two with weight zero?

*Check.* Lean-checked for this lottery: `MathlibExtTest.GameTheory.NashReversionExercises.e131_target`, `MathlibExtTest.GameTheory.NashReversionExercises.e131_inequalities`, `MathlibExtTest.GameTheory.NashReversionExercises.e131_isSubgamePerfect_iff` and `MathlibExtTest.GameTheory.NashReversionExercises.e131_deviation_half`. The extension to draws of zero weight is worked separately in the solution.

**E13.2 (transfer).** In the stage game below, player 1 chooses U or D and player 2 chooses L, R or X.

| | L | R | X |
| --- | --- | --- | --- |
| **U** | 4, 4 | 1, 5 | 0, 0 |
| **D** | 5, 1 | 2, 2 | 0, 0 |

1. Show that (D, R) is the unique Nash equilibrium.
2. Compute both players' minmax values.
3. Use the lottery that recommends (U, L) and (D, L) with probability 1/2 each and Nash reversion to (D, R). Find the target and the threshold.
4. What threshold would one wrongly compute for player 1 by using her minmax value instead of her equilibrium payoff?
5. Now let the lottery's outcomes be all six pure profiles, with weight zero on the four that part 3 does not use, each outcome recommending itself. Recompute the threshold.

*Check.* Lean-checked for parts 1–4: `MathlibExtTest.GameTheory.NashReversionExercises.e132_unique`, `MathlibExtTest.GameTheory.NashReversionExercises.e132_minmax_one`, `MathlibExtTest.GameTheory.NashReversionExercises.e132_minmax_two`, `MathlibExtTest.GameTheory.NashReversionExercises.e132_target`, `MathlibExtTest.GameTheory.NashReversionExercises.e132_isSubgamePerfect_iff` and `MathlibExtTest.GameTheory.NashReversionExercises.e132_minmax_threshold_wrong`. For part 5, `MathlibExtTest.GameTheory.NashReversionExercises.e132_six_outcome_device` checks the constraint at (U, X) and failure at the two-outcome threshold. The solution checks the remaining draws to establish sufficiency.

**E13.3 (boundary, chicken).** In chicken, each player swerves (S) or goes straight (G): (S, S) gives (3, 3), (S, G) gives (1, 4), (G, S) gives (4, 1) and (G, G) gives (0, 0).

1. Find the mixed Nash equilibrium and its payoff.
2. Sustain (3, 3) by reversion to the mixed equilibrium, with private independent draws. Find the threshold.
3. Why does nobody need to check, during punishment, whether the opponents' realized actions match their mixtures?
4. In each cooperative period, a fresh fair public coin recommends (S, S) or (G, S). After a deviation the players switch permanently to the mixed equilibrium from part 1. Does this policy sustain its target (7/2, 2) for any discount factor in $[0,1)$?

*Check.* Lean-checked for this game and its stated recommendations: `MathlibExtTest.GameTheory.NashReversionExercises.e133_isMixedNash`, `MathlibExtTest.GameTheory.NashReversionExercises.e133_e`, `MathlibExtTest.GameTheory.NashReversionExercises.e133_isSubgamePerfect_iff`, `MathlibExtTest.GameTheory.NashReversionExercises.e133_value` and `MathlibExtTest.GameTheory.NashReversionExercises.e133_not_sustained`. Part 3 asks for an interpretation of punishment. Part 4 rules out only the stated fresh-coin policy; the solution’s comparison with a different policy is worked.

**E13.4 (boundary).** Explain why each of the following falls short of the theorem: (a) replacing the lottery by a deterministic cycle of profiles; (b) assuming that some strategy profile attains $x$ and checking only the average incentive; (c) a single grim-trigger calculation.

*Check.* Worked reasoning. Lean companion for (b): `MathlibExtTest.GameTheory.FriedmanFolkTheorem.pd_average_test_passes_but_not_isSubgamePerfect`.

**E13.5 (Lean-checked companion).** A fair public coin recommends (C, C) on heads and (C, D) on tails, where player 1 cooperates and player 2 defects; after any deviation both defect forever.

1. Compute the target and check it exceeds the stage-equilibrium payoff.
2. Find the exact set of $\delta$ for which the profile is subgame perfect, and the binding player and recommendation.
3. At $\delta=\tfrac34$, compare player 1's incentive averaged over the coin with the incentive after heads.

*Check.* Lean-checked: `MathlibExtTest.GameTheory.FriedmanFolkTheorem.pd_value`, `MathlibExtTest.GameTheory.FriedmanFolkTheorem.pd_isSubgamePerfect_iff`, `MathlibExtTest.GameTheory.FriedmanFolkTheorem.pd_average_test_passes_but_not_isSubgamePerfect`.

## Week 14. Reproduction, information boundaries and further reading

**E14.1.** From the grim-trigger theorem of Week 12, decide subgame perfection at $\delta=0$, $1/4$, $1/2$ and $3/4$, and give the deviation value whenever it fails.

*Check.* Lean-checked: the course client [`CredibleContinuation.lean`](examples/CredibleContinuation.lean) checks equilibrium or failure at all four discounts, as do `MathlibExtTest.GameTheory.GrimTriggerEquilibrium.not_spe_zero`, `MathlibExtTest.GameTheory.GrimTriggerEquilibrium.not_spe_quarter`, `MathlibExtTest.GameTheory.GrimTriggerEquilibrium.spe_half` and `MathlibExtTest.GameTheory.GrimTriggerEquilibrium.spe_three_quarters`. For the deviation payoffs, substitute zero and one quarter into `MathlibExtTest.GameTheory.GrimTriggerEquilibrium.value_defectForever`; `MathlibExtTest.GameTheory.GrimTriggerEquilibrium.defectForever_profitable` checks the strict gain at one quarter.

**E14.2.** Decide what grim trigger prescribes after the dirty history (D, C), (C, C), oldest period first, and what its value is at $\delta=\tfrac34$. Say which theorems you used.

*Check.* Lean-checked: the course client [`CredibleContinuation.lean`](examples/CredibleContinuation.lean), using `MathlibExt.GameTheory.GrimTriggerEquilibrium.value_grim`.

**E14.3.** For a known horizon of seven rounds, state what every subgame perfect equilibrium does, and why one exists.

*Check.* Lean-checked: the course client [`CredibleContinuation.lean`](examples/CredibleContinuation.lean), using `MathlibExt.GameTheory.RepeatedPrisonersDilemma.Payoffs.classic_isSubgamePerfect_iff`, `MathlibExt.GameTheory.RepeatedPrisonersDilemma.Payoffs.classic_exists_isSubgamePerfect`.

**E14.4.** Change the temptation payoff to 6, keeping $R=3$, $P=1$ and $S=0$. Rederive the grim-trigger threshold and check it at $\delta=0.59$ and $\delta=0.6$.

*Check.* The course client [`CredibleContinuation.lean`](examples/CredibleContinuation.lean) derives the new threshold from `MathlibExt.GameTheory.GrimTriggerEquilibrium.grim_isSubgamePerfect_iff`. The two numerical checks follow by comparing 0.59 and 0.6 with that threshold.

**E14.5 (monitoring).** Signals here are deterministic public signals of the joint action, seen by both players after each period. Each player also knows her own past actions privately; the question concerns strategies that depend only on the public signal history.

1. The signal reports only the first player's action (player `0` in Lean). Construct two histories with the same signal history but different grim-trigger states, and conclude that no strategy that depends only on public signals prescribes grim trigger's actions.
2. The signal reports only whether both players cooperated. Show that a strategy depending only on the signals prescribes grim trigger's actions after every history.
3. The signal reports whether the two actions were equal. Show that it separates (C, C) from each unilateral defection, and yet no strategy depending only on the signals prescribes grim trigger's actions.
4. State the exact condition on a signal under which such a strategy exists, and prove it. Does this say anything about equilibrium?

*Check.* Lean-checked: part 1 by `MathlibExt.GameTheory.GrimTriggerMonitoring.not_implements`, `MathlibExtTest.GameTheory.GrimTriggerMonitoring.observeZero_not_implements`; part 2 by `MathlibExt.GameTheory.GrimTriggerMonitoring.implements_bothCooperated`; part 3 by `MathlibExtTest.GameTheory.GrimTriggerMonitoring.parity_allCoop_ne`, `MathlibExtTest.GameTheory.GrimTriggerMonitoring.parity_not_implements`; part 4 by `MathlibExt.GameTheory.GrimTriggerMonitoring.exists_implements_iff`.

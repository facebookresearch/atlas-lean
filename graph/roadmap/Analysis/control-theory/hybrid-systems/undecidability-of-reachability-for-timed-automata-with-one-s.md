# Undecidability of reachability for timed automata with one stopwatch

Reachability is undecidable for timed automata extended with one stopwatch: there is no algorithm that, given a timed
automaton with one additional variable whose rate is $0$ or $1$ in each location and which need not be reset when its rate changes,
together with a target location, decides whether the target is reachable (Henzinger, Kopke, Puri and Varaiya). The proof is
an effective reduction from the halting problem for two-counter machines that encodes the counter value $u$ as the clock value $2^{-u}$,
with gadgets for increment, decrement and zero test, respecting the source model's guards and resets; the machine halts if
and only if the target is reachable.

## Expansion

This node states a precise result.

A good expansion adds a page for each pending prerequisite below and links it under the dependency sections.

- Statement prerequisite: Turing machine.
- Proof prerequisite: Minsky: two-counter machines are universal.

- Prove that it is undecidable whether a two-counter machine halts, where a two-counter machine has a finite control and two counters ranging over the nonnegative integers, both initially $0$, its instructions branch on whether a counter is $0$, increment a counter, or decrement a counter (leaving the value $0$ unchanged), and it halts when it reaches a specified halting location (used without proof in Henzinger, Kopke, Puri and Varaiya, 1998, §4, p. 37).
- Prove that if a variable $c$ of constant slope $k > 0$ and a clock $a$ are in a location with invariant $a \le W$ and $c \le kW$, which is entered by an edge that resets $a$ to $0$, has a self-loop that resets $c$ to $0$ when $c = kW$, and is left by an edge enabled when $a = W$, then every value $x$ of $c$ on entering with $0 < x < kW$ is again the value of $c$ on leaving (Henzinger, Kopke, Puri and Varaiya, 1998, §4.1, wrapping lemma, p. 38).
- Prove that if clocks $a$, $c$ and $d$ are in a location with invariant $a, c, d \le W$, which is entered by an edge that resets $a$ to $0$, has a self-loop that resets $c$ and $d$ to $0$ when $c = W$ and $d = W$, and is left by an edge enabled when $a = W$, and $c$ and $d$ have values $x$ and $y$ with $0 < x, y < W$ on entering, then the location can be left if and only if $x = y$, and then both $c$ and $d$ have the value $x$ on leaving (stated without proof in Henzinger, Kopke, Puri and Varaiya, 1998, §4.1, equality lemma, p. 39).
- Prove that if variables $c$ and $d$ of constant slopes $k_1 \ne 0$ and $k_2$ and a clock $a$ are in a location with invariant $a \le W$, $c \le k_1 W$ and $d \le k_2 W$ (each inequality on $c$ or $d$ reversed when its slope is negative), which is entered by an edge that resets $a$ and $d$ to $0$, has a self-loop that resets $c$ and $d$ to $0$ when $c = k_1 W$, and is left by an edge enabled when $a = W$, then for every value $x$ of $c$ on entering with $0 < x < k_1 W$ ($k_1 W < x < 0$ if $k_1 < 0$), on leaving $c$ has the value $x$ and $d$ the value $\frac{k_2}{k_1} x$ (stated without proof in Henzinger, Kopke, Puri and Varaiya, 1998, §4.1, assignment lemma and its footnote, p. 39).
- Prove that, with wrapping constant $W = 4$ and a counter value $u$ encoded as the clock value $2^{1-u}$, a fragment using the stopwatch $z$ doubles the value $x$ of a clock $c$ encoding a counter value $u \ge 1$, so that $c$ then encodes $u - 1$: it performs $z := c$ with the assignment fragment, keeps $z$ at slope $0$ until $c$ reaches $W$ again, then gives $z$ slope $1$ until $a$ reaches $W$, when $z = 2x$, and performs $c := z$ with the assignment fragment (stated without proof in Henzinger, Kopke, Puri and Varaiya, 1998, §4.1, proof of Theorem 4.1, case $k_1 \ne 0$ and $k_2 = 0$, p. 40).
- Prove that, in the same encoding, a fragment using the stopwatch and two auxiliary clocks $b$ and $b'$ halves the value of a clock $c$, so that $c$ then encodes $u + 1$: it guesses a value in $b$ nondeterministically, performs $b' := 2b$ with the doubling fragment, checks $c = b'$ with the equality fragment, and if the check succeeds performs $c := b$ with the assignment fragment (stated without proof in Henzinger, Kopke, Puri and Varaiya, 1998, §4.1, proof of Theorem 4.1, case $k_1 \ne 0$ and $k_2 = 0$, p. 40).
- Prove that, in the same encoding, a fragment sets a clock to encode the counter value $0$, that is, to the value $2$ when $a = 0$, and a fragment tests whether a clock encodes $0$, leaving by one edge if its value is $2$ when $a = 0$ and by another edge otherwise (stated without proof in Henzinger, Kopke, Puri and Varaiya, 1998, §4.1, proof of Theorem 4.1, case $k_1 \ne 0$ and $k_2 = 0$, p. 40).

## Depends on

- [Rectangular and initialized rectangular automata](rectangular-and-initialized-rectangular-automata.md)

## Proof depends on

None.

## Sources

- What's Decidable About Hybrid Automata? — T. A. Henzinger, P. W. Kopke, A. Puri, P. Varaiya, UC Berkeley Memorandum UCB/ERL M98/22 (preliminary version STOC 1995), Abstract; Sec. 1; Sec. 4.1, Theorem 4.1 and its proof (case of slopes $k_1 \ne 0$ and $k_2 = 0$). <https://www2.eecs.berkeley.edu/Pubs/TechRpts//1998/ERL-98-22.pdf>
- UC Berkeley Memorandum UCB/ERL M98/22 (1998), read; published as T. A. Henzinger, P. W. Kopke, A. Puri and P. Varaiya, “What's decidable about hybrid automata?”, *J. Comput. System Sci.* 57 (1998), 94–124.

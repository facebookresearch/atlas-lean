# A odd is square holds

With $m = 8$, let $a(0) = -1$, $a(1) = 4$, $a(2) = -13 + 6(m-1) + 3(m-1)^2 = 176$, $a(3) = (m^2 - 8)^2 = 3136$ and

$$a(n) = m^4 a(n-4) + (2m)^2 a(n-3) - 4a(n-1) = 4096\,a(n-4) + 256\,a(n-3) - 4a(n-1) \quad (n \ge 4).$$

Then $a(2n+1)$ is a perfect square for every $n \ge 0$.

## Remarks

**The source's claims beyond the statement above.** The On-Line Encyclopedia of Integer Sequences, A113254, entry by Creighton Dement (18 November 2005), defines the sequence as the case $m = 8$ of "a family of 4th-order linear recurrence sequences given by `a(n) = m^4*a(n-4) + (2*m)^2*a(n-3) - 4*a(n-1), a(0) = -1, a(1) = 4, a(2) = -13 + 6*(m-1) + 3*(m-1)^2, a(3) = (-8+m^2)^2`" (its name), and conjectures, in its first comment: "Conjecture: `a(m, 2*n+1)` is a perfect square for all m,n (see A113249)." (the first `%C` line, revision #32 of 17 August 2026). Its second comment, by Ralf Stephan (25 May 2026), gives an account of a proof: "This was proved in the case m = 8 (this sequence) by an autonomous AI agent, see the Lean file. The proof uses an auxiliary sequence Y (a second-order recurrence) and shows the odd-indexed terms satisfy `a(2n+1) = Y(n)^2` by induction over a three-term window." (Its "the Lean file" is the entry's linked "AlphaProof Nexus: A113254 Lean file", one of its `%H` lines.)

## Sources

- The On-Line Encyclopedia of Integer Sequences, A113254, <https://oeis.org/A113254>, revision #32 (17 August 2026): its name, its first comment (the conjecture) and its second comment, by Ralf Stephan (25 May 2026); entry by Creighton Dement, 18 November 2005.

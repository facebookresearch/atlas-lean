# Interactive arguments

Fix a function $f$ from finite bitstrings to a finite set with a fixed bitstring encoding. In the following uniform bounded-channel model a deterministic prover $P$ first sends a value $y$ on common input $x$. This claim is separate from the next $k(n)$ message slots, where $n=|x|$. Either party may send first after the claim; thereafter the senders alternate. Each sees $x$, $y$ and the transmitted messages in order. The verifier $V$ also sees a private tape $r$ of independent fair bits. It uses the same tape when sending and when deciding whether to accept. The message count, tape length and payload capacity per slot are fixed natural-coefficient polynomials in $n$; only the prefix fitting in a slot is transmitted. The verifier's send and decision functions have uniform polynomial-time Turing implementations on these views. With $x$, $r$ and a prover strategy $A$ fixed, the transcript and decision are deterministic. Write $p(A,x)$ for the probability of acceptance over $r$.

For fixed $\delta_c,\delta_s\in[0,1]$, an **interactive proof** and an **argument** share the same completeness requirement. The prescribed prover's claim and replies are computable, but need not be polynomial-time computable. On **every** input $x$ it claims $f(x)$ and $p(P,x)\geq 1-\delta_c$. Their soundness requirements are:

- **Interactive proof (statistical soundness).** For every deterministic strategy $A$ and every input $x$ on which $A$ initially claims a value other than $f(x)$, $p(A,x)\leq\delta_s$.
- **Argument (computational soundness).** For every deterministic strategy $A$ whose initial claim and replies both have uniform polynomial-time Turing implementations, and **every** input $x$ on which its initial claim is wrong, $p(A,x)\leq\delta_s$. Only the strategy class changes; there is no exception for short inputs.

- **Separately named eventual computational variant.** For each fixed efficient $A$ there exists $N_A$ such that $p(A,x)\leq\delta_s$ for all inputs with $|x|\geq N_A$ on which its claim is wrong. Honest truth and completeness still hold at every length. This is not the ordinary argument condition.

## Comparing the conditions

Pointwise computational soundness implies the eventual condition by taking $N_A=0$; a finite exception can matter in the reverse direction. No hardness assumption or separation of complexity classes is asserted.

## Model and source

The schedules specify the protocols considered here; they are not a representation theorem for all possible protocols. The initial claim and the $k(n)$ subsequent transmissions are counted separately; the latter take $\lceil k(n)/2\rceil$ rounds. Thaler calls a system valid when both errors are at most $1/3$.

- Justin Thaler, [*Proofs, Arguments, and Zero-Knowledge*](https://people.cs.georgetown.edu/jthaler/ProofsArgsAndZK.pdf), manuscript dated 18 July 2023, §3.1, Definition 3.1 (printed pp. 23–24); §3.2, Definition 3.2 (p. 24) and its discussion (pp. 24–25).

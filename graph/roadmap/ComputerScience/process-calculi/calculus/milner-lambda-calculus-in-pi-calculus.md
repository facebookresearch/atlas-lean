# Milner's theorem: faithful encoding of the $\lambda$-calculus in the $\pi$-calculus

Both lazy (call-by-name) and call-by-value untyped $\lambda$-calculus embed faithfully into the monadic $\pi$-calculus: $\beta$-reduction is simulated by internal communication, convergence to an abstraction is preserved and reflected, and weak bisimilarity of encoded processes is sound for $\beta$- and $\beta_v$-equality.

**Theorem (Milner, 1992, Sections 3–5).** In the monadic $\pi$-calculus equipped with weak bisimilarity $\approx$, for each untyped $\lambda$-term $M$ and each designated *location channel* name $p$ (the channel on which the encoding of $M$ announces its value and interacts with its environment), define the call-by-name (lazy) encoding $\llbracket M \rrbracket_p$ inductively by:

$$
\llbracket x \rrbracket_p = \bar{x}\langle p \rangle, \qquad \llbracket \lambda x.\, M \rrbracket_p = p(x).\, p(q).\, \llbracket M \rrbracket_q, \qquad \llbracket M\, N \rrbracket_p = (\nu v)(\nu x)\!\left(\llbracket M \rrbracket_v \mid \bar{v}\langle x \rangle.\, \bar{v}\langle p \rangle \mid !\, x(q).\, \llbracket N \rrbracket_q\right).
$$

Then:

1. (**Lazy call-by-name operational correspondence and soundness**)
   - (*Simulation*) Whenever $M \to_{\mathrm{lazy}} M'$, $\llbracket M \rrbracket_p \Rightarrow \approx \llbracket M' \rrbracket_p$ (reducing via internal $\tau$-steps to a process weakly bisimilar to $\llbracket M' \rrbracket_p$, matching administrative $\tau$-steps up to $\approx$).
   - (*Convergence reflection and preservation*) $M$ converges to a $\lambda$-abstraction under lazy reduction if and only if $\llbracket M \rrbracket_p$ can reduce via $\tau$-steps to a process capable of an observable input on $p$.
   - (*$\beta$-soundness*) If $M =_{\beta} N$ (in particular under lazy reduction), then $\llbracket M \rrbracket_p \approx \llbracket N \rrbracket_p$.
2. (**Call-by-value operational correspondence and soundness**) Under Milner's call-by-value encoding $\llbracket M \rrbracket_p^{\mathrm{cbv}}$ into the monadic $\pi$-calculus:
   - (*Simulation*) Whenever $M \to_{\mathrm{cbv}} M'$ in Plotkin's call-by-value $\lambda$-calculus, $\llbracket M \rrbracket_p^{\mathrm{cbv}} \Rightarrow \approx \llbracket M' \rrbracket_p^{\mathrm{cbv}}$.
   - (*Convergence reflection and preservation*) $M$ converges to a value under call-by-value reduction if and only if $\llbracket M \rrbracket_p^{\mathrm{cbv}}$ reduces via $\tau$-steps to a process able to perform an observable output on the location channel $p$.
   - (*$\beta_v$-soundness*) If $M =_{\beta_v} N$ in Plotkin's call-by-value $\lambda$-calculus, then $\llbracket M \rrbracket_p^{\mathrm{cbv}} \approx \llbracket N \rrbracket_p^{\mathrm{cbv}}$.

## Depends on

- [Processes of the π-calculus](the-calculus-syntax-substitution-structural-cong/proc.md)
- [Reduction relation of the π-calculus](the-calculus-syntax-substitution-structural-cong/step.md)
- [Late transition semantics of the π-calculus](../late-bisimulation-in-the-pi-calculus/late-transition-semantics-of-the-pi-calculus.md)
- [Weak bisimilarity is bisimilarity of the saturated system](../bisimulation/iff-hom-bisimilarity-saturate.md)
- [β-reduction](../../type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)

## Proof depends on

None.

## Expansion

Add planned prerequisite pages for weak bisimilarity $\approx$ specialized to the $\pi$-calculus late transition semantics (building on [weak bisimilarity on labeled transition systems](../bisimulation/iff-hom-bisimilarity-saturate.md)) and for lazy call-by-name ($\to_{\mathrm{lazy}}$) and Plotkin call-by-value ($\to_{\mathrm{cbv}}$) reduction strategies. Prove Milner's replication theorems (for a replicated server $!\, x(q).\, P$ whose trigger name $x$ is private, parallel clients share identical replicated copies up to strong/weak bisimilarity), the substitution lemma $\llbracket M[N/x] \rrbracket_p \approx (\nu x)(\llbracket M \rrbracket_p \mid !\, x(q).\, \llbracket N \rrbracket_q)$ (Milner, 1992, Section 3), and the three operational-correspondence and soundness clauses for both lazy call-by-name (Section 3) and call-by-value (Section 5) encodings.

## Sources

- R. Milner, "Functions as processes", *Mathematical Structures in Computer Science* 2(2) (1992), 119–141, Sections 3–5 (conference version: *ICALP 1990*, LNCS 443, 167–180).

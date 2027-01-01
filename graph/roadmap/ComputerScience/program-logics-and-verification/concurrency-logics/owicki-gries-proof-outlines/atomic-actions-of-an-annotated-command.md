# Atomic actions of an annotated command

Collect the pairs of enabling sets and atomic
actions. A basic action contributes `(r, Sum.inl f)` and an `await` contributes
`(r ∩ b, Sum.inr body)`, treating its entire body as a single action. Sequences and conditionals
collect the actions of both subcommands, and loops collect those of the body, without adding
or restricting actions by their own guards or annotations. See Prensa Nieto,
*Hoare Logic for Parallel Programs*, §1.4, `OG_Hoare.atomics`.

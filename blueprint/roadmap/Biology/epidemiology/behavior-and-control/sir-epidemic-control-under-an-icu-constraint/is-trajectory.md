# Trajectory under a contact-rate input

`(S, I)` solves `S' = -β(t) S I`,
`I' = β(t) S I - γ I` on `[0, ∞)` in the Carathéodory sense: it is a trajectory
(`ICUConstrainedSIR.IsSolution`) of the base ICU model with transmission rate `βmax` and contact
reduction `u(t) = βmax - β(t)`, so that only `βmax - u(t) = β(t)` enters. `isTrajectory_iff` spells
out the continuity and the integrated equations.

## Sources

- Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 4.1, eqs. (19)–(20), with absolutely continuous integral curves as in Section 3, assumption (A2).

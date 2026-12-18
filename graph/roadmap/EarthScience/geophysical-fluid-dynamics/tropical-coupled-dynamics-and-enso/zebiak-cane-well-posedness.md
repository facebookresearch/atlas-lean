# Well-posedness of coupled Zebiak–Cane equations

For which initial and boundary data does a Zebiak–Cane ocean coupled to a Gill-type atmosphere have a unique solution that varies continuously with the data? The question concerns the spatial equations before discretization, not the [modes of a given Jacobian](modified-zebiak-cane-coupled-modes.md).

Xie and Jin describe the coupling through surface heating and wind stress. Their appendix gives an iteration for the atmospheric response and selected ocean equations, including the evolution of temperature in the surface layer. These specify the modelling context for the question, not a well-posedness theorem.

## Depends on

None.

## Proof depends on

None.

## Expansion

A full formulation needs a source for one complete system: the reduced-gravity shallow-water equations, the heat balance within the mixed layer, the atmospheric response and the laws coupling them. Specify the spatial domain, boundary conditions, admissible initial fields and any compatibility conditions. Distinguish the atmospheric equations from the algorithm used to solve them. State existence, uniqueness and continuous dependence only for the solution class, norms and time interval justified by a source.

## Sources

- R. Xie and F.-F. Jin, [*Two Leading ENSO Modes and El Niño Types in the Zebiak–Cane Model*](https://www.osti.gov/servlets/purl/1541844), *Journal of Climate* 31 (1 March 2018), §2a, pp. 1944–1945, for the model components and their coupling; Appendix, pp. 1958–1960, Eqs. (A1)–(A6) for the atmosphere and (A7)–(A9) for the surface layer.

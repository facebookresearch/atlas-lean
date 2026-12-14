# Least-index selection

Given a finite set of numbered arms, select its least element, or
arm zero if the set is empty. This is a deterministic convention; it does not read reward values.

## Sources

- J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), Figure 3. The source does not specify this selector and randomizes ties during rejection.

# Reading a bond graph and a Newman projection

Draw four carbon vertices in a row. Now draw one carbon with the other three as neighbors. Bending the drawing on paper cannot turn the first skeleton into the second. By contrast, turning one end of a model around a single bond can change the view down that bond without changing the skeleton at all.

## What the graph remembers

In a [molecular graph with bond orders](../molecular-string-representations/molecular-graphs-under-valence-constraints.md), vertices carry atom types and edges record which pairs are bonded and with what multiplicity. In the two carbon skeletons above, let every edge be single and complete each carbon's four bonds with hydrogens. Both formulas are C₄H₁₀. Their carbon-neighbor counts in increasing order are `1,1,2,2` and `1,1,1,3`. Any atom-type- and bond-preserving correspondence would preserve those counts. These are different constitutions, not different drawings of one constitution. The valence count is bookkeeping, not a test of stability.

## What an end-on view adds

Look along the carbon–carbon bond of an ethane model, keeping the front carbon still. In a Newman projection draw its three bonds as spokes from the center and the three rear bonds from the rim. Start with each rear spoke behind a front spoke (eclipsed). Turn the rear group by 60 degrees: its spokes now fall between the front spokes (staggered). The relative angle changed; the list of bonded pairs did not. Turning the *entire* model by a rigid rotation instead preserves all its internal angles.

Try the distinction on paper: mark one front spoke and one rear spoke. Rotate the page, then redraw only the rear group. Which operation can change the angle between your marks? Geometry explains the difference between the drawings. The energy difference and the rate of interconversion are physical questions; neither is an edge attribute in the connectivity graph.

## Sources

- John McMurry, *Organic Chemistry*, 10th ed., [§3.2, “Alkanes and Alkane Isomers”](https://openstax.org/books/organic-chemistry/pages/3-2-alkanes-and-alkane-isomers): the opening discussion compares straight and branched C₄H₁₀; Fig. 3.3 redraws the straight chain to show that connectivity does not specify geometry.
- McMurry, [§3.6, “Conformations of Ethane,” Figs. 3.6–3.8](https://openstax.org/books/organic-chemistry/pages/3-6-conformations-of-ethane): bond rotation, the Newman projection, and the empirical distinction between eclipsed and staggered conformations.

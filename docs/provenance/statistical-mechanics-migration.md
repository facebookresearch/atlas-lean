# Migration of `Atlas/StatisticalMechanics`

Part of [#5408](https://github.com/facebookresearch/atlas-lean/issues/5408).

The unconditional headline results of this archived development, and the modules they depend on,
were ported to Lean 4.35.0 / Mathlib v4.35.0 and moved into the root libraries. The tables below
map each ported source file to its new module; [Not ported](#not-ported) accounts for the rest.

## Archive

The development is no longer in the repository tree. Its last version is archived at revision
[`b3e6456f202e219dc2713f0ef14afb0f7a4c9c2d`](https://github.com/facebookresearch/atlas-lean/tree/b3e6456f202e219dc2713f0ef14afb0f7a4c9c2d/Atlas/StatisticalMechanics),
the merge of [#10859](https://github.com/facebookresearch/atlas-lean/pull/10859), its last change.
Every source path in this record is a path at that revision. Besides its Lean files and this record,
which was `Atlas/StatisticalMechanics/MIGRATED.md`, the directory held two files that are not Lean
modules and hold only the copyright header: `Code/Universality/HexInfraScratch.lean.tmp` and
`Code/Walls/rc5_tmpproto2.lean.bak`.

## MathlibExt

| Source file | Module |
| --- | --- |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/RussoInfluence.lean` | `MathlibExt.Probability.Percolation.RussoInfluence` |
| `Atlas/StatisticalMechanics/Code/Foundations/BirkhoffPointwise.lean` | `MathlibExt.Dynamics.Ergodic.KingmanSigned.BirkhoffPointwise` |
| `Atlas/StatisticalMechanics/Code/Foundations/CondDistribution.lean` | `MathlibExt.Probability.Configuration.CondDistribution` |
| `Atlas/StatisticalMechanics/Code/Foundations/ConfigSpace.lean` | `MathlibExt.Probability.Configuration.ConfigSpace` |
| `Atlas/StatisticalMechanics/Code/Foundations/CylinderDeriv.lean` | `MathlibExt.Probability.Configuration.CylinderDeriv` |
| `Atlas/StatisticalMechanics/Code/Foundations/Ergodicity.lean` | `MathlibExt.Probability.Configuration.Ergodicity` |
| `Atlas/StatisticalMechanics/Code/Foundations/Kingman.lean` | `MathlibExt.Dynamics.Ergodic.KingmanSigned.Basic` |
| `Atlas/StatisticalMechanics/Code/Foundations/KingmanAE.lean` | `MathlibExt.Dynamics.Ergodic.KingmanSigned.AE` |
| `Atlas/StatisticalMechanics/Code/Foundations/KingmanFilling.lean` | `MathlibExt.Dynamics.Ergodic.KingmanSigned.Filling` |
| `Atlas/StatisticalMechanics/Code/Foundations/KingmanSigned.lean` | `MathlibExt.Dynamics.Ergodic.KingmanSigned` |
| `Atlas/StatisticalMechanics/Code/Foundations/MaximalErgodicGarsia.lean` | `MathlibExt.Dynamics.Ergodic.KingmanSigned.MaximalErgodic` |
| `Atlas/StatisticalMechanics/Code/Foundations/MonotoneLimit.lean` | `MathlibExt.Probability.Configuration.MonotoneLimit` |
| `Atlas/StatisticalMechanics/Code/Foundations/ProductMeasure.lean` | `MathlibExt.Probability.Configuration.ProductMeasure` |
| `Atlas/StatisticalMechanics/Code/Foundations/Prokhorov.lean` | `MathlibExt.Probability.Configuration.Prokhorov` |
| `Atlas/StatisticalMechanics/Code/Foundations/StochasticDomination.lean` | `MathlibExt.Probability.StochasticOrder.StochasticDomination` |
| `Atlas/StatisticalMechanics/Code/Foundations/Strassen.lean` | `MathlibExt.Probability.StochasticOrder.Strassen` |
| `Atlas/StatisticalMechanics/Code/Foundations/StrassenFull.lean` | `MathlibExt.Probability.StochasticOrder.StrassenFinite` |
| `Atlas/StatisticalMechanics/Code/Foundations/WeakConvergence.lean` | `MathlibExt.Probability.Configuration.WeakConvergence` |
| `Atlas/StatisticalMechanics/Code/Inequalities/BK.lean` | `MathlibExt.Probability.CorrelationInequalities.BK` |
| `Atlas/StatisticalMechanics/Code/Inequalities/DisjointOccurrence.lean` | `MathlibExt.Probability.CorrelationInequalities.DisjointOccurrence` |
| `Atlas/StatisticalMechanics/Code/Inequalities/FKG.lean` | `MathlibExt.Probability.CorrelationInequalities.FKG` |
| `Atlas/StatisticalMechanics/Code/Inequalities/Harris.lean` | `MathlibExt.Probability.CorrelationInequalities.Harris` |
| `Atlas/StatisticalMechanics/Code/Inequalities/IncreasingEvent.lean` | `MathlibExt.Probability.CorrelationInequalities.IncreasingEvent` |
| `Atlas/StatisticalMechanics/Code/Inequalities/Pivotal.lean` | `MathlibExt.Probability.CorrelationInequalities.Pivotal` |
| `Atlas/StatisticalMechanics/Code/Inequalities/Reimer.lean` | `MathlibExt.Probability.CorrelationInequalities.Reimer` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerButterfly.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerMixedMonotone` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerButterflyClose.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerWeightedPairs` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerButterflyProve.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerSymmetricWeights` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerButterflyProve2.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerDownCompressionPairs` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerButterflyProve3.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerIteratedCompression` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerButterflyStep.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerDisjointPairCount` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerClose2.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerSpecialCases` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerCompressLib.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerFamilyEvents` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerCompression.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerCompression` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerDoubled.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerDoubled` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerDoubled2.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerDoubledCompression` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerEndpointProve.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerDoubledEvents` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerFiberClose.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerDisjointDetermined` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerStep.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerStep` |
| `Atlas/StatisticalMechanics/Code/Inequalities/Russo.lean` | `MathlibExt.Probability.CorrelationInequalities.Russo` |
| `Atlas/StatisticalMechanics/Code/Lattice/ArcSides.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.ArcSides` |
| `Atlas/StatisticalMechanics/Code/Lattice/BdEdgeMatchStarHull.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.BdEdgeMatchStarHull` |
| `Atlas/StatisticalMechanics/Code/Lattice/BoundaryConditions.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.BoundaryConditions` |
| `Atlas/StatisticalMechanics/Code/Lattice/BoundaryConnected.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.BoundaryConnected` |
| `Atlas/StatisticalMechanics/Code/Lattice/BoxSurfaceVolume.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.BoxSurfaceVolume` |
| `Atlas/StatisticalMechanics/Code/Lattice/CanonicalContour.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.CanonicalContour` |
| `Atlas/StatisticalMechanics/Code/Lattice/ClosedContourSeparation.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.ClosedContourSeparation` |
| `Atlas/StatisticalMechanics/Code/Lattice/Clusters.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.Clusters` |
| `Atlas/StatisticalMechanics/Code/Lattice/ContourAnchor.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.ContourAnchor` |
| `Atlas/StatisticalMechanics/Code/Lattice/ContourLinksExits.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.ContourLinksExits` |
| `Atlas/StatisticalMechanics/Code/Lattice/CornerBalance.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.CornerBalance` |
| `Atlas/StatisticalMechanics/Code/Lattice/CrossingParity.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.CrossingParity` |
| `Atlas/StatisticalMechanics/Code/Lattice/Cyclomatic.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.Cyclomatic` |
| `Atlas/StatisticalMechanics/Code/Lattice/DartDef.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.DartDef` |
| `Atlas/StatisticalMechanics/Code/Lattice/DartInjective.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.DartInjective` |
| `Atlas/StatisticalMechanics/Code/Lattice/DartNext.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.DartNext` |
| `Atlas/StatisticalMechanics/Code/Lattice/DartOrbit.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.DartOrbit` |
| `Atlas/StatisticalMechanics/Code/Lattice/EarRemoval.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.CornerBalanceDomino` |
| `Atlas/StatisticalMechanics/Code/Lattice/EnclosingLength.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.EnclosingLength` |
| `Atlas/StatisticalMechanics/Code/Lattice/EulerComponentCount.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.EulerComponentCount` |
| `Atlas/StatisticalMechanics/Code/Lattice/EulerFaces.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.EulerFaces` |
| `Atlas/StatisticalMechanics/Code/Lattice/EulerFaces2.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.CycleRank` |
| `Atlas/StatisticalMechanics/Code/Lattice/EulerGeneral.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.EulerGeneral` |
| `Atlas/StatisticalMechanics/Code/Lattice/EulerGeometricFaces.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.EulerGeometricFaces` |
| `Atlas/StatisticalMechanics/Code/Lattice/FaceComponentBijection.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.FaceComponentBijection` |
| `Atlas/StatisticalMechanics/Code/Lattice/FaceRegion.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.FaceRegion` |
| `Atlas/StatisticalMechanics/Code/Lattice/FloodFillConnected.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.FloodFillConnected` |
| `Atlas/StatisticalMechanics/Code/Lattice/HypercubicLattice.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.HypercubicLattice` |
| `Atlas/StatisticalMechanics/Code/Lattice/InsideConnected.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.InsideConnected` |
| `Atlas/StatisticalMechanics/Code/Lattice/InterfaceConnected.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.InterfaceConnected` |
| `Atlas/StatisticalMechanics/Code/Lattice/InterfaceOrbit.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.InterfaceOrbit` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanBridgeCycle.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanBridgeCycle` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanClusterBridge.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanClusterBridge` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanContour.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanContour` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanCoresUnify.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.SeparatingSide` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanCrossingCount.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanCrossingCount` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanCycleRank.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanCycleRank` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanCycleSpace.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanCycleSpace` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanCycleSpace2.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.FaithfulEvenPeel` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanEnclosure.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanEnclosure` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanEnclosureDuality.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanEnclosureDuality` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanEulerInduction.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanEulerInduction` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanEulerSeparation.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanEulerSeparation` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanEvenBiconditional.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanEvenBiconditional` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanEvenClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.EvenContourColoring` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanExteriorClosure.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanExteriorClosure` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanFaithfulCount.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanFaithfulCount` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanFiniteDetour.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.ExteriorReconnect` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanGeneralCount.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanGeneralCount` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanIsCyclesCount.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanIsCyclesCount` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanKeepDual.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.KeepResidueExamples` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanKeepReconnect.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.KeepReconnectCounterexample` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanLeftRegionInterior.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanLeftRegionInterior` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanOuterFaceUnique.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanOuterFaceUnique` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanSeparationFinish.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.RegionGraphAddEdge` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanSingleCycle.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanSingleCycle` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanVeblenPeel.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanVeblenPeel` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanVeblenStep.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanVeblenStep` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanWindingClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.EdgeFlipClosedContour` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanWindingConstruct.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanWindingConstruct` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanZ2.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanZ2` |
| `Atlas/StatisticalMechanics/Code/Lattice/LeftFace.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.LeftFace` |
| `Atlas/StatisticalMechanics/Code/Lattice/MinimalPeriodLoop.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.MinimalPeriodLoop` |
| `Atlas/StatisticalMechanics/Code/Lattice/NoDiagTouchClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.StarHull` |
| `Atlas/StatisticalMechanics/Code/Lattice/NoPinchDual.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.NoPinchDual` |
| `Atlas/StatisticalMechanics/Code/Lattice/NoPinchMatching.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.NoPinchMatching` |
| `Atlas/StatisticalMechanics/Code/Lattice/OrbitEncloses.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitEncloses` |
| `Atlas/StatisticalMechanics/Code/Lattice/OrbitExteriorEven.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitExteriorEven` |
| `Atlas/StatisticalMechanics/Code/Lattice/OrbitInteriorOdd.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitInteriorOdd` |
| `Atlas/StatisticalMechanics/Code/Lattice/OrbitLoopBridge.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitLoopBridge` |
| `Atlas/StatisticalMechanics/Code/Lattice/OrbitWindingWitness.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitWindingWitness` |
| `Atlas/StatisticalMechanics/Code/Lattice/PathVisitsRow.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.PathVisitsRow` |
| `Atlas/StatisticalMechanics/Code/Lattice/PlanarDual.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.PlanarDual` |
| `Atlas/StatisticalMechanics/Code/Lattice/PlanarFaceGeometric.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.PlanarFaceGeometric` |
| `Atlas/StatisticalMechanics/Code/Lattice/PlanarTopology.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.PlanarTopology` |
| `Atlas/StatisticalMechanics/Code/Lattice/RotationSystemFaces.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.RotationSystemFaces` |
| `Atlas/StatisticalMechanics/Code/Lattice/SegmentConn.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.SegmentConn` |
| `Atlas/StatisticalMechanics/Code/Lattice/TreeNoSepEuler.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TreeNoSepEuler` |
| `Atlas/StatisticalMechanics/Code/Lattice/TurningNumber.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber` |
| `Atlas/StatisticalMechanics/Code/Lattice/TwoPathsCrossWinding.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TwoPathsCrossWinding` |
| `Atlas/StatisticalMechanics/Code/Lattice/Umlaufsatz.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.Umlaufsatz` |
| `Atlas/StatisticalMechanics/Code/Lattice/UmlaufsatzSingleCycle.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.UmlaufsatzSingleCycle` |
| `Atlas/StatisticalMechanics/Code/Lattice/UniqueInfiniteComponent.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.UniqueInfiniteComponent` |
| `Atlas/StatisticalMechanics/Code/Lattice/Wall1EmbeddingRetry.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.FaceMultiplicityOne` |
| `Atlas/StatisticalMechanics/Code/Lattice/WhitneyBridge.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.WhitneyBridge` |
| `Atlas/StatisticalMechanics/Code/Lattice/WhitneyCorrect.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.CutColoring` |
| `Atlas/StatisticalMechanics/Code/Lattice/WindingColoring.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.WindingColoring` |
| `Atlas/StatisticalMechanics/Code/Onsager/BaseCase.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.DirectionWalk` |
| `Atlas/StatisticalMechanics/Code/Onsager/CellConnect.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.CellCornerCountLocal` |
| `Atlas/StatisticalMechanics/Code/Onsager/CellConnect2.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.CellLocalChange` |
| `Atlas/StatisticalMechanics/Code/Onsager/CellCount.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.CellCount` |
| `Atlas/StatisticalMechanics/Code/Onsager/CellEuler.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.CellEuler` |
| `Atlas/StatisticalMechanics/Code/Onsager/CellEulerBound.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.CellEulerBound` |
| `Atlas/StatisticalMechanics/Code/Onsager/CellEulerFaithful.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.InteriorEulerBound` |
| `Atlas/StatisticalMechanics/Code/Onsager/CellGaussBonnet.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.CellGaussBonnetLocal` |
| `Atlas/StatisticalMechanics/Code/Onsager/CellGaussBonnetGlobal.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.CellGaussBonnet` |
| `Atlas/StatisticalMechanics/Code/Onsager/CellPinch.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.CellPinch` |
| `Atlas/StatisticalMechanics/Code/Onsager/EdgeUnique.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.EdgeUnique` |
| `Atlas/StatisticalMechanics/Code/Onsager/GeneralInterior.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.LatticePolygonInterior` |
| `Atlas/StatisticalMechanics/Code/Onsager/GeneralUmlaufsatz.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.LatticeUmlaufsatz` |
| `Atlas/StatisticalMechanics/Code/Onsager/InsideClimb.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.InsidePropagation` |
| `Atlas/StatisticalMechanics/Code/Onsager/InsideConnected.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.TopCornerCellInside` |
| `Atlas/StatisticalMechanics/Code/Onsager/InteriorCells.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.InteriorCells` |
| `Atlas/StatisticalMechanics/Code/Onsager/JedBridge.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkPlanarSubgraph` |
| `Atlas/StatisticalMechanics/Code/Onsager/JordanParity.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.JordanParity` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWMatrix.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.KacWardMatrix` |
| `Atlas/StatisticalMechanics/Code/Onsager/LeftCornerE.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.LeftCornerE` |
| `Atlas/StatisticalMechanics/Code/Onsager/LeftCornerN.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.LeftCornerN` |
| `Atlas/StatisticalMechanics/Code/Onsager/LeftCornerS.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.LeftCornerS` |
| `Atlas/StatisticalMechanics/Code/Onsager/LeftCornerW.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.LeftCornerW` |
| `Atlas/StatisticalMechanics/Code/Onsager/MasterCorner.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.CornerWeights` |
| `Atlas/StatisticalMechanics/Code/Onsager/NoDoubleWind.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkVertices` |
| `Atlas/StatisticalMechanics/Code/Onsager/NoDoubleWind2.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.TurnCount` |
| `Atlas/StatisticalMechanics/Code/Onsager/Orientation.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.Orientation` |
| `Atlas/StatisticalMechanics/Code/Onsager/PinchFree.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.PinchFree` |
| `Atlas/StatisticalMechanics/Code/Onsager/RayFlipH.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.RayFlipH` |
| `Atlas/StatisticalMechanics/Code/Onsager/RayFlipV.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.RayFlipV` |
| `Atlas/StatisticalMechanics/Code/Onsager/SingleTopRun.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.TopRowWestRun` |
| `Atlas/StatisticalMechanics/Code/Onsager/StraightCorner.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.StraightCorner` |
| `Atlas/StatisticalMechanics/Code/Onsager/TopRow.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.TopRow` |
| `Atlas/StatisticalMechanics/Code/Onsager/TurningTelescope.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.TurningTelescope` |
| `Atlas/StatisticalMechanics/Code/Onsager/UmlaufsatzFinal.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.Umlaufsatz` |
| `Atlas/StatisticalMechanics/Code/Onsager/UmlaufsatzStrip.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.ExtremeCorners` |
| `Atlas/StatisticalMechanics/Code/Onsager/WalkCellBoundary.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkCellBoundary` |
| `Atlas/StatisticalMechanics/Code/Onsager/WalkCellBridge.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkCellBridge` |
| `Atlas/StatisticalMechanics/Code/Onsager/WalkCellLocal.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkCellLocal` |
| `Atlas/StatisticalMechanics/Code/Onsager/WalkCellRegion.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkCellRegion` |
| `Atlas/StatisticalMechanics/Code/Onsager/WalkCornerSum.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkCornerSum` |
| `Atlas/StatisticalMechanics/Code/Onsager/WalkCrossing.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkCrossing` |
| `Atlas/StatisticalMechanics/Code/Onsager/WalkCrossingV.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkCrossingV` |
| `Atlas/StatisticalMechanics/Code/Percolation/BurtonKeane.lean` | `MathlibExt.Probability.Percolation.InfiniteClusterCount` |
| `Atlas/StatisticalMechanics/Code/Percolation/ClusterDualContour.lean` | removed during review (duplicate or vacuous); its definition `DiscreteJordanSeparation` was ported in the second round (below) |
| `Atlas/StatisticalMechanics/Code/Percolation/CylinderDerivative.lean` | `MathlibExt.Probability.Percolation.CylinderDerivative` |
| `Atlas/StatisticalMechanics/Code/Percolation/DctDifferential.lean` | `MathlibExt.Probability.Percolation.DctDifferential` |
| `Atlas/StatisticalMechanics/Code/Percolation/DctDifferentialFull.lean` | `MathlibExt.Probability.Percolation.ConnectionsInsideSet` |
| `Atlas/StatisticalMechanics/Code/Percolation/DctItem2.lean` | `MathlibExt.Probability.Percolation.DifferentialInequality` |
| `Atlas/StatisticalMechanics/Code/Percolation/DctSurfacePartition.lean` | `MathlibExt.Probability.Percolation.DctSurfacePartition` |
| `Atlas/StatisticalMechanics/Code/Percolation/Exploration.lean` | `MathlibExt.Probability.Percolation.Exploration` |
| `Atlas/StatisticalMechanics/Code/Percolation/LastExit.lean` | `MathlibExt.Probability.Percolation.LastExit` |
| `Atlas/StatisticalMechanics/Code/Percolation/OffClusterIndep.lean` | `MathlibExt.Probability.Percolation.OffClusterIndep` |
| `Atlas/StatisticalMechanics/Code/Percolation/PcNontrivial.lean` | `MathlibExt.Probability.Percolation.PcNontrivial` |
| `Atlas/StatisticalMechanics/Code/Percolation/PcUpper.lean` | `MathlibExt.Probability.Percolation.PcUpper` |
| `Atlas/StatisticalMechanics/Code/Percolation/PcUpperUncond.lean` | `MathlibExt.Probability.Percolation.PcUpperEnclosure` |
| `Atlas/StatisticalMechanics/Code/Percolation/Sharpness.lean` | `MathlibExt.Probability.Percolation.SharpnessFromInputs` |
| `Atlas/StatisticalMechanics/Code/Percolation/SharpnessUnconditional.lean` | `MathlibExt.Probability.Percolation.SharpnessTheorem` |
| `Atlas/StatisticalMechanics/Code/Percolation/SubcriticalDecay.lean` | `MathlibExt.Probability.Percolation.SubcriticalDecay` |
| `Atlas/StatisticalMechanics/Code/Percolation/SubcriticalDecayFull.lean` | `MathlibExt.Probability.Percolation.TranslationInvariance` |
| `Atlas/StatisticalMechanics/Code/Percolation/SurfaceReassembly.lean` | `MathlibExt.Probability.Percolation.SurfaceReassembly` |
| `Atlas/StatisticalMechanics/Code/Percolation/Theta.lean` | `MathlibExt.Probability.Percolation.Theta` |
| `Atlas/StatisticalMechanics/Code/Percolation/TildePc.lean` | `MathlibExt.Probability.Percolation.TildePc` |
| `Atlas/StatisticalMechanics/Code/Probability/BonamiTensorize.lean` | `MathlibExt.Probability.Hypercontractivity.BonamiTensorize` |
| `Atlas/StatisticalMechanics/Code/Probability/BonamiTwoPoint.lean` | `MathlibExt.Probability.Hypercontractivity.BonamiTwoPoint` |
| `Atlas/StatisticalMechanics/Code/Probability/InfiniteBK.lean` | `MathlibExt.Probability.CorrelationInequalities.InfiniteBK` |
| `Atlas/StatisticalMechanics/Code/Probability/InfiniteHarris.lean` | `MathlibExt.Probability.CorrelationInequalities.InfiniteHarris` |
| `Atlas/StatisticalMechanics/Code/Probability/InhomogeneousProduct.lean` | `MathlibExt.Probability.CorrelationInequalities.InhomogeneousBK` |
| `Atlas/StatisticalMechanics/Code/Probability/PBiasedConvexity.lean` | `MathlibExt.Probability.Hypercontractivity.PBiasedConvexity` |
| `Atlas/StatisticalMechanics/Code/Probability/PBiasedIntegralHC.lean` | `MathlibExt.Probability.Hypercontractivity.PBiasedIntegralHC` |
| `Atlas/StatisticalMechanics/Code/Probability/PBiasedTwoPoint.lean` | `MathlibExt.Probability.Hypercontractivity.PBiasedTwoPoint` |
| `Atlas/StatisticalMechanics/Code/Probability/VectorTwoPoint.lean` | `MathlibExt.Probability.Hypercontractivity.VectorTwoPoint` |
| `Atlas/StatisticalMechanics/Code/RSW/Defs.lean` | `MathlibExt.Probability.Percolation.RSW.Defs` |
| `Atlas/StatisticalMechanics/Code/RSW/Strip.lean` | `MathlibExt.Probability.Percolation.RSW.Strip` |
| `Atlas/StatisticalMechanics/Code/SLE/Defs.lean` | `MathlibExt.Analysis.Complex.Loewner.Defs` |
| `Atlas/StatisticalMechanics/Code/SLE/LoewnerExistence.lean` | `MathlibExt.Analysis.Complex.Loewner.LoewnerExistence` |
| `Atlas/StatisticalMechanics/Code/SLE/LoewnerMaximal.lean` | `MathlibExt.Analysis.Complex.Loewner.LoewnerMaximal` |
| `Atlas/StatisticalMechanics/Code/SLE/LoewnerODE.lean` | `MathlibExt.Analysis.Complex.Loewner.LoewnerODE` |
| `Atlas/StatisticalMechanics/Code/SLE/LoewnerProps.lean` | `MathlibExt.Analysis.Complex.Loewner.LoewnerProps` |
| `Atlas/StatisticalMechanics/Code/Sharpness/PivotalFactor.lean` | `MathlibExt.Probability.Percolation.PivotalFactor` |
| `Atlas/StatisticalMechanics/Code/TwoDim/Crossings.lean` | `MathlibExt.Probability.Percolation.TwoDimensional.Crossings` |
| `Atlas/StatisticalMechanics/Code/TwoDim/KestenThresholdRoute.lean` | `MathlibExt.Probability.Percolation.SharpThresholdKKL` |
| `Atlas/StatisticalMechanics/Code/TwoDim/SharpThresholdFromRusso.lean` | `MathlibExt.Probability.Percolation.SharpThreshold` |
| `Atlas/StatisticalMechanics/Code/Universality/Defs.lean` | `MathlibExt.Probability.Percolation.Universality.Defs` |
| `Atlas/StatisticalMechanics/Code/Universality/HVIntersection.lean` | `MathlibExt.Probability.Percolation.Universality.HVIntersection` |
| `Atlas/StatisticalMechanics/Code/Universality/RSWStrip.lean` | `MathlibExt.Probability.Percolation.Universality.RSWStrip` |
| `Atlas/StatisticalMechanics/Code/Universality/VSeparates.lean` | `MathlibExt.Probability.Percolation.Universality.VSeparates` |
| `Atlas/StatisticalMechanics/Code/Universality/VSeparatesFixed.lean` | `MathlibExt.Probability.Percolation.Universality.CrossingSeparation` |
| `Atlas/StatisticalMechanics/Code/Walls/euceuler.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.CellEulerCharacteristic` |
| `Atlas/StatisticalMechanics/Code/Walls/wadangledefect.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.AngleDefect` |

## CSLibExt

| Source file | Module |
| --- | --- |
| `Atlas/StatisticalMechanics/Code/Inequalities/OSSS.lean` | `CSLibExt.Complexity.BooleanFunctions.OSSS` |
| `Atlas/StatisticalMechanics/Code/OSSS/Poincare.lean` | `CSLibExt.Complexity.BooleanFunctions.Poincare` |
| `Atlas/StatisticalMechanics/Code/Probability/BourgainPerCoord.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.BourgainPerCoord` |
| `Atlas/StatisticalMechanics/Code/Probability/ConvexGapHC.lean` | `CSLibExt.Complexity.BooleanFunctions.Hypercontractivity.ConvexGapHC` |
| `Atlas/StatisticalMechanics/Code/Probability/DegreeTruncation.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.DegreeTruncation` |
| `Atlas/StatisticalMechanics/Code/Probability/EntropySubadd.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.EntropySubadd` |
| `Atlas/StatisticalMechanics/Code/Probability/FSMartingale.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.FSMartingale` |
| `Atlas/StatisticalMechanics/Code/Probability/FSPerEdge.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.FSPerEdge` |
| `Atlas/StatisticalMechanics/Code/Probability/FSRhoOptimise.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.FSRhoOptimise` |
| `Atlas/StatisticalMechanics/Code/Probability/FullRangeHC.lean` | `CSLibExt.Complexity.BooleanFunctions.Hypercontractivity.FullRangeHC` |
| `Atlas/StatisticalMechanics/Code/Probability/KKLInequality.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.KKLInequality` |
| `Atlas/StatisticalMechanics/Code/Probability/KKLLogOptimisation.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.KKLLogOptimisation` |
| `Atlas/StatisticalMechanics/Code/Probability/KKLLogSobolev.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.KKLLogSobolev` |
| `Atlas/StatisticalMechanics/Code/Probability/KKLfromHC.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.KKLfromHC` |
| `Atlas/StatisticalMechanics/Code/Probability/KKLpBiased.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.KKLpBiased` |
| `Atlas/StatisticalMechanics/Code/Probability/MaxElementDecomp.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.MaxElementDecomp` |
| `Atlas/StatisticalMechanics/Code/Probability/PBiasedTensorize.lean` | `CSLibExt.Complexity.BooleanFunctions.Hypercontractivity.PBiasedTensorize` |
| `Atlas/StatisticalMechanics/Code/Probability/RhoOptimiseClose2.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.KKLUniform` |
| `Atlas/StatisticalMechanics/Code/Probability/TwoPointHCqGt2.lean` | `CSLibExt.Complexity.BooleanFunctions.Hypercontractivity.CappedExponentGap` |
| `Atlas/StatisticalMechanics/Code/TwoDim/KKLWire.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.KKLEvents` |

## PhyslibExt

| Source file | Module |
| --- | --- |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/DichotomyFull.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.SelfDualCritical` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/SelfDualValue.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.SelfDualValue` |
| `Atlas/StatisticalMechanics/Code/FK/AdditiveGluing.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.AdditiveGluing` |
| `Atlas/StatisticalMechanics/Code/FK/AvgDensityCollapse.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.AvgDensityCollapse` |
| `Atlas/StatisticalMechanics/Code/FK/BoundaryDecay.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BoundaryDecay` |
| `Atlas/StatisticalMechanics/Code/FK/BoundaryInfluenceDecay.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BoundaryInfluenceDecay` |
| `Atlas/StatisticalMechanics/Code/FK/BoxCrossGraph.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BoxCrossGraph` |
| `Atlas/StatisticalMechanics/Code/FK/BoxFeketeData.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FreeEnergyNearSubadditive` |
| `Atlas/StatisticalMechanics/Code/FK/BoxFeketePerVolume.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FreeEnergyDyadic` |
| `Atlas/StatisticalMechanics/Code/FK/BoxSecantData.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FreeWiredClusterCount` |
| `Atlas/StatisticalMechanics/Code/FK/BoxTailLimit.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BoxTailLimit` |
| `Atlas/StatisticalMechanics/Code/FK/BoxTiling.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BoxTiling` |
| `Atlas/StatisticalMechanics/Code/FK/BulkDeviationProof.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FreeTranslationInvariance` |
| `Atlas/StatisticalMechanics/Code/FK/CenteredFreeEnergy.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CenteredFreeEnergy` |
| `Atlas/StatisticalMechanics/Code/FK/Comparison.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Comparison` |
| `Atlas/StatisticalMechanics/Code/FK/ComparisonHolley.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ComparisonHolley` |
| `Atlas/StatisticalMechanics/Code/FK/ConvexDerivLimit.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ConvexDerivLimit` |
| `Atlas/StatisticalMechanics/Code/FK/CriticalPoint.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint` |
| `Atlas/StatisticalMechanics/Code/FK/CrossBoxGeneralKeystone.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.WiredErgodicity` |
| `Atlas/StatisticalMechanics/Code/FK/CylinderDecayClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TranslationInvarianceFromHomogeneity` |
| `Atlas/StatisticalMechanics/Code/FK/DecayOfCorrelations.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.DecayOfCorrelations` |
| `Atlas/StatisticalMechanics/Code/FK/DensityBounds.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.DensityBounds` |
| `Atlas/StatisticalMechanics/Code/FK/DensityFiniteToInfinite.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.DensityFiniteToInfinite` |
| `Atlas/StatisticalMechanics/Code/FK/DisjointGraphFactorizeClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.DisjointBoxFactorization` |
| `Atlas/StatisticalMechanics/Code/FK/DlrSandwich.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.DlrSandwich` |
| `Atlas/StatisticalMechanics/Code/FK/DomainMarkov.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.DomainMarkov` |
| `Atlas/StatisticalMechanics/Code/FK/EdgeConfigZ.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.EdgePartitionFunction` |
| `Atlas/StatisticalMechanics/Code/FK/EdgeMarginal.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.EdgeMarginal` |
| `Atlas/StatisticalMechanics/Code/FK/EdwardsSokal.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.EdwardsSokal` |
| `Atlas/StatisticalMechanics/Code/FK/EdwardsSokalFull.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PottsCorrelation` |
| `Atlas/StatisticalMechanics/Code/FK/ErgodicExtremeUpgrade.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ErgodicIsExtreme` |
| `Atlas/StatisticalMechanics/Code/FK/Ergodicity.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Ergodicity` |
| `Atlas/StatisticalMechanics/Code/FK/EsCorrelations.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.EsCorrelations` |
| `Atlas/StatisticalMechanics/Code/FK/FKDensityDeriv.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FKDensityDeriv` |
| `Atlas/StatisticalMechanics/Code/FK/FKDisjointBoxDomainMarkov.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FKDisjointBoxDomainMarkov` |
| `Atlas/StatisticalMechanics/Code/FK/FKDisjointBoxReduce.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FKDisjointBoxReduce` |
| `Atlas/StatisticalMechanics/Code/FK/FKErgodicClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ExtremeIsErgodic` |
| `Atlas/StatisticalMechanics/Code/FK/FKErgodicFull.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.InfiniteVolumeTranslationInvariance` |
| `Atlas/StatisticalMechanics/Code/FK/FKG.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FKG` |
| `Atlas/StatisticalMechanics/Code/FK/FKGeneralQConsumer.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.UniquenessGeneralQ` |
| `Atlas/StatisticalMechanics/Code/FK/FKInterfaceSubadd.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FKInterfaceSubadd` |
| `Atlas/StatisticalMechanics/Code/FK/FKLimitsClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.WiredTranslationInvariance` |
| `Atlas/StatisticalMechanics/Code/FK/FKMixingClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ErgodicOfMixing` |
| `Atlas/StatisticalMechanics/Code/FK/FKMixingUpperClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ErgodicOfUpperDecay` |
| `Atlas/StatisticalMechanics/Code/FK/FKPressureDeriv.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FKPressureDeriv` |
| `Atlas/StatisticalMechanics/Code/FK/FKTwoBoxDecoupling.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FKTwoBoxDecoupling` |
| `Atlas/StatisticalMechanics/Code/FK/FKUniqPerEdge.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FKUniqPerEdge` |
| `Atlas/StatisticalMechanics/Code/FK/FKUniqPrimitives.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BoxSurfaceRatio` |
| `Atlas/StatisticalMechanics/Code/FK/FKUniquenessClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.EdgeDensityQ2` |
| `Atlas/StatisticalMechanics/Code/FK/FKUniquenessClose2.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.MonotoneInPBoundaryCondition` |
| `Atlas/StatisticalMechanics/Code/FK/FKUniquenessClose3.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.UniquenessFromSecant` |
| `Atlas/StatisticalMechanics/Code/FK/FKUniquenessDensity.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FKUniquenessDensity` |
| `Atlas/StatisticalMechanics/Code/FK/FKUniquenessFull.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.UniquenessOffCountable` |
| `Atlas/StatisticalMechanics/Code/FK/FKUniquenessSkeleton.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.UniquenessFromFreeEnergy` |
| `Atlas/StatisticalMechanics/Code/FK/FKWiredDomainMonotone.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FKWiredDomainMonotone` |
| `Atlas/StatisticalMechanics/Code/FK/FeketeLimit.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FeketeLimit` |
| `Atlas/StatisticalMechanics/Code/FK/FiniteEnergy.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FiniteEnergy` |
| `Atlas/StatisticalMechanics/Code/FK/FiniteVolumeShift.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FiniteVolumeShift` |
| `Atlas/StatisticalMechanics/Code/FK/FreePercolationFull.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FreePercolationAbovePc` |
| `Atlas/StatisticalMechanics/Code/FK/FreeWeakLimit.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FreeWeakLimit` |
| `Atlas/StatisticalMechanics/Code/FK/GenuineEdgeCollapse.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.GenuineEdgeCollapse` |
| `Atlas/StatisticalMechanics/Code/FK/HolleyCoupling.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.HolleyCoupling` |
| `Atlas/StatisticalMechanics/Code/FK/IVPressureConvex.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.IVPressureConvex` |
| `Atlas/StatisticalMechanics/Code/FK/IVTranslationInvariance.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.IVTranslationInvariance` |
| `Atlas/StatisticalMechanics/Code/FK/InducedBC.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.InducedBC` |
| `Atlas/StatisticalMechanics/Code/FK/InfiniteVolume.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.InfiniteVolume` |
| `Atlas/StatisticalMechanics/Code/FK/IntegralDecayClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.EdgeIndicatorShiftDecay` |
| `Atlas/StatisticalMechanics/Code/FK/IntegralShiftDecay.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.IntegralShiftDecay` |
| `Atlas/StatisticalMechanics/Code/FK/IvProperties.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.IvProperties` |
| `Atlas/StatisticalMechanics/Code/FK/IvPropertiesFull.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.InfiniteVolumeFKG` |
| `Atlas/StatisticalMechanics/Code/FK/LimitCommutation.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.LimitCommutation` |
| `Atlas/StatisticalMechanics/Code/FK/Limits.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Limits` |
| `Atlas/StatisticalMechanics/Code/FK/LimitsInfinite.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.LimitsInfinite` |
| `Atlas/StatisticalMechanics/Code/FK/MonoBC.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.MonoBC` |
| `Atlas/StatisticalMechanics/Code/FK/MonotoneVolumeLimit.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.MonotoneVolumeLimit` |
| `Atlas/StatisticalMechanics/Code/FK/MonotoneWeakLimit.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.MonotoneWeakLimit` |
| `Atlas/StatisticalMechanics/Code/FK/MultiEdgeDecay.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.MultiEdgeDecay` |
| `Atlas/StatisticalMechanics/Code/FK/OffCentreCarrier.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.OffCentreCarrier` |
| `Atlas/StatisticalMechanics/Code/FK/OffCentreDomination.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.OffCentreDomination` |
| `Atlas/StatisticalMechanics/Code/FK/OffCentreSandwichProof.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.OffCentreSandwich` |
| `Atlas/StatisticalMechanics/Code/FK/OneSidedContinuity.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.OneSidedContinuity` |
| `Atlas/StatisticalMechanics/Code/FK/OrderTransition.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.OrderTransition` |
| `Atlas/StatisticalMechanics/Code/FK/PcNontrivial.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PcNontrivial` |
| `Atlas/StatisticalMechanics/Code/FK/PcUpperUncond.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PcLtOnePeierls` |
| `Atlas/StatisticalMechanics/Code/FK/Potts.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Potts` |
| `Atlas/StatisticalMechanics/Code/FK/PressureDiff.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PressureDiff` |
| `Atlas/StatisticalMechanics/Code/FK/QuadrantPartition.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.QuadrantPartition` |
| `Atlas/StatisticalMechanics/Code/FK/RandomCluster.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.RandomCluster` |
| `Atlas/StatisticalMechanics/Code/FK/RotationInvariance.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.RotationInvariance` |
| `Atlas/StatisticalMechanics/Code/FK/RussoDerivativeBeta.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.RussoDerivativeBeta` |
| `Atlas/StatisticalMechanics/Code/FK/RussoDerivativeBetaSum.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.RussoDerivativeBetaSum` |
| `Atlas/StatisticalMechanics/Code/FK/SecantClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.LogitFreeEnergyComparison` |
| `Atlas/StatisticalMechanics/Code/FK/SpatialCollapse.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.SpatialCollapse` |
| `Atlas/StatisticalMechanics/Code/FK/SuperMultiplicative.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.SuperMultiplicative` |
| `Atlas/StatisticalMechanics/Code/FK/TailLimit.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TailLimit` |
| `Atlas/StatisticalMechanics/Code/FK/ThetaZeroBelowPc.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ThetaZeroBelowPc` |
| `Atlas/StatisticalMechanics/Code/FK/Tilt.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Tilt` |
| `Atlas/StatisticalMechanics/Code/FK/TiltSecant.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TiltSecant` |
| `Atlas/StatisticalMechanics/Code/FK/TranslationCofinal.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TranslationCofinal` |
| `Atlas/StatisticalMechanics/Code/FK/TranslationInvariance.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TranslationInvariance` |
| `Atlas/StatisticalMechanics/Code/FK/TwoPoint.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TwoPoint` |
| `Atlas/StatisticalMechanics/Code/FK/TwoPointInfinite.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TwoPointInfinite` |
| `Atlas/StatisticalMechanics/Code/FK/TwoPointPositiveFull.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TwoPointConnectivity` |
| `Atlas/StatisticalMechanics/Code/FK/UniformBulkDeviation.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.UniformBulkDeviation` |
| `Atlas/StatisticalMechanics/Code/FK/Uniqueness.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Uniqueness` |
| `Atlas/StatisticalMechanics/Code/FK/WiredBoxLimit.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.WiredBoxLimit` |
| `Atlas/StatisticalMechanics/Code/FK/WiredDomChain.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.WiredDomChain` |
| `Atlas/StatisticalMechanics/Code/FK/WiredDominationInner.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.WiredDominationInner` |
| `Atlas/StatisticalMechanics/Code/FK/WiredPressureDeriv.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.WiredPressureDeriv` |
| `Atlas/StatisticalMechanics/Code/FrontierA/LeeYangAsano.lean` | `PhyslibExt.CondensedMatter.IsingModel.LeeYang.LeeYangAsano` |
| `Atlas/StatisticalMechanics/Code/FrontierA/LeeYangDisjointUnion.lean` | `PhyslibExt.CondensedMatter.IsingModel.LeeYang.LeeYangDisjointUnion` |
| `Atlas/StatisticalMechanics/Code/FrontierA/LeeYangSingleEdge.lean` | `PhyslibExt.CondensedMatter.IsingModel.LeeYang.LeeYangSingleEdge` |
| `Atlas/StatisticalMechanics/Code/FrontierB/LeeYangPolynomial.lean` | `PhyslibExt.CondensedMatter.IsingModel.LeeYang.LeeYangPolynomial` |
| `Atlas/StatisticalMechanics/Code/FrontierC/LeeYangSymmetry.lean` | `PhyslibExt.CondensedMatter.IsingModel.LeeYang.LeeYangSymmetry` |
| `Atlas/StatisticalMechanics/Code/Ising/AeTailInvariantClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.InvariantEventsTail` |
| `Atlas/StatisticalMechanics/Code/Ising/AeTailInvariantProve2.lean` | `PhyslibExt.CondensedMatter.IsingModel.PlusStateZeroOne` |
| `Atlas/StatisticalMechanics/Code/Ising/AizenmanBarsky.lean` | `PhyslibExt.CondensedMatter.IsingModel.AizenmanBarsky` |
| `Atlas/StatisticalMechanics/Code/Ising/AizenmanHdom.lean` | `PhyslibExt.CondensedMatter.IsingModel.AizenmanHdom` |
| `Atlas/StatisticalMechanics/Code/Ising/AizenmanInclusionExclusion.lean` | `PhyslibExt.CondensedMatter.IsingModel.AizenmanInclusionExclusion` |
| `Atlas/StatisticalMechanics/Code/Ising/AizenmanSignDominance.lean` | `PhyslibExt.CondensedMatter.IsingModel.AizenmanSignDominance` |
| `Atlas/StatisticalMechanics/Code/Ising/AizenmanTrueBackbone.lean` | `PhyslibExt.CondensedMatter.IsingModel.AizenmanTrueBackbone` |
| `Atlas/StatisticalMechanics/Code/Ising/CorrelationRatio.lean` | `PhyslibExt.CondensedMatter.IsingModel.CorrelationRatio` |
| `Atlas/StatisticalMechanics/Code/Ising/CurrentWeight.lean` | `PhyslibExt.CondensedMatter.IsingModel.CurrentWeight` |
| `Atlas/StatisticalMechanics/Code/Ising/DLR.lean` | `PhyslibExt.CondensedMatter.IsingModel.DLR` |
| `Atlas/StatisticalMechanics/Code/Ising/EvenSubgraphDecomp.lean` | `PhyslibExt.CondensedMatter.IsingModel.KWClosedWalkParity` |
| `Atlas/StatisticalMechanics/Code/Ising/FVConsistencyProve.lean` | `PhyslibExt.CondensedMatter.IsingModel.PlusStateDLRConsistency` |
| `Atlas/StatisticalMechanics/Code/Ising/FiniteVolumeDomain.lean` | `PhyslibExt.CondensedMatter.IsingModel.FiniteVolumeDomain` |
| `Atlas/StatisticalMechanics/Code/Ising/FiniteVolumeRelabel.lean` | `PhyslibExt.CondensedMatter.IsingModel.FiniteVolumeRelabel` |
| `Atlas/StatisticalMechanics/Code/Ising/FiniteVolumeSum.lean` | `PhyslibExt.CondensedMatter.IsingModel.FiniteVolumeSum` |
| `Atlas/StatisticalMechanics/Code/Ising/GHSDistinctSite.lean` | `PhyslibExt.CondensedMatter.IsingModel.GHSDistinctSite` |
| `Atlas/StatisticalMechanics/Code/Ising/GHSDuplicateVariable.lean` | `PhyslibExt.CondensedMatter.IsingModel.GHSDuplicateVariable` |
| `Atlas/StatisticalMechanics/Code/Ising/GHSInhomVertexPartition.lean` | `PhyslibExt.CondensedMatter.IsingModel.GHSInhomVertexPartition` |
| `Atlas/StatisticalMechanics/Code/Ising/GHSInhomogeneous.lean` | `PhyslibExt.CondensedMatter.IsingModel.GHSInhomogeneous` |
| `Atlas/StatisticalMechanics/Code/Ising/GHSLebowitz.lean` | `PhyslibExt.CondensedMatter.IsingModel.GHSLebowitz` |
| `Atlas/StatisticalMechanics/Code/Ising/GHSThreePoint.lean` | `PhyslibExt.CondensedMatter.IsingModel.GHSThreePoint` |
| `Atlas/StatisticalMechanics/Code/Ising/GHSVertexPartition.lean` | `PhyslibExt.CondensedMatter.IsingModel.GHSVertexPartition` |
| `Atlas/StatisticalMechanics/Code/Ising/GKS.lean` | `PhyslibExt.CondensedMatter.IsingModel.GKS` |
| `Atlas/StatisticalMechanics/Code/Ising/GKS2.lean` | `PhyslibExt.CondensedMatter.IsingModel.GKS2` |
| `Atlas/StatisticalMechanics/Code/Ising/Gibbs.lean` | `PhyslibExt.CondensedMatter.IsingModel.Gibbs` |
| `Atlas/StatisticalMechanics/Code/Ising/GibbsChoquet.lean` | `PhyslibExt.CondensedMatter.IsingModel.GibbsChoquet` |
| `Atlas/StatisticalMechanics/Code/Ising/GibbsExtreme.lean` | `PhyslibExt.CondensedMatter.IsingModel.GibbsExtreme` |
| `Atlas/StatisticalMechanics/Code/Ising/GibbsExtremeClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.PlusStateExtremeErgodic` |
| `Atlas/StatisticalMechanics/Code/Ising/GibbsSimplex.lean` | `PhyslibExt.CondensedMatter.IsingModel.GibbsSimplex` |
| `Atlas/StatisticalMechanics/Code/Ising/GibbsSimplexInfinite.lean` | `PhyslibExt.CondensedMatter.IsingModel.GibbsSimplexInfinite` |
| `Atlas/StatisticalMechanics/Code/Ising/GibbsSimplexUncond.lean` | `PhyslibExt.CondensedMatter.IsingModel.PlusStateErgodicOfDecay` |
| `Atlas/StatisticalMechanics/Code/Ising/InfiniteVolume.lean` | `PhyslibExt.CondensedMatter.IsingModel.InfiniteVolume` |
| `Atlas/StatisticalMechanics/Code/Ising/IsingBoxSqueeze.lean` | `PhyslibExt.CondensedMatter.IsingModel.IsingBoxSqueeze` |
| `Atlas/StatisticalMechanics/Code/Ising/IsingCrossBoxCap.lean` | `PhyslibExt.CondensedMatter.IsingModel.PlusStateUpperDecay` |
| `Atlas/StatisticalMechanics/Code/Ising/IsingFKGLayer.lean` | `PhyslibExt.CondensedMatter.IsingModel.IsingFKGLayer` |
| `Atlas/StatisticalMechanics/Code/Ising/IsingPlusErgodicClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.PlusStateErgodicOfUpperDecay` |
| `Atlas/StatisticalMechanics/Code/Ising/IsingPlusTIClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.PlusStateTIOfHomogeneous` |
| `Atlas/StatisticalMechanics/Code/Ising/IsingPlusTIFromPlacement.lean` | `PhyslibExt.CondensedMatter.IsingModel.PlusStateErgodic` |
| `Atlas/StatisticalMechanics/Code/Ising/IsingTranslatedBoxClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.PlusStateTranslatedBoxes` |
| `Atlas/StatisticalMechanics/Code/Ising/KWClosedWalkParity.lean` | `PhyslibExt.CondensedMatter.IsingModel.KWClosedWalkParity` |
| `Atlas/StatisticalMechanics/Code/Ising/KWDualBijection.lean` | `PhyslibExt.CondensedMatter.IsingModel.KWDualBijection` |
| `Atlas/StatisticalMechanics/Code/Ising/KWSelfDuality.lean` | `PhyslibExt.CondensedMatter.IsingModel.KWSelfDuality` |
| `Atlas/StatisticalMechanics/Code/Ising/KramersWannierClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.KramersWannierCutMatching` |
| `Atlas/StatisticalMechanics/Code/Ising/KramersWannierDuality.lean` | `PhyslibExt.CondensedMatter.IsingModel.KramersWannierDuality` |
| `Atlas/StatisticalMechanics/Code/Ising/KramersWannierEvenToCut.lean` | `PhyslibExt.CondensedMatter.IsingModel.KramersWannierEvenToCut` |
| `Atlas/StatisticalMechanics/Code/Ising/KramersWannierGeneral.lean` | `PhyslibExt.CondensedMatter.IsingModel.KramersWannierGeneral` |
| `Atlas/StatisticalMechanics/Code/Ising/MagNonneg.lean` | `PhyslibExt.CondensedMatter.IsingModel.MagNonneg` |
| `Atlas/StatisticalMechanics/Code/Ising/Magnetization.lean` | `PhyslibExt.CondensedMatter.IsingModel.Magnetization` |
| `Atlas/StatisticalMechanics/Code/Ising/OuterContourWindingClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.PeierlsSquareLattice` |
| `Atlas/StatisticalMechanics/Code/Ising/Peierls.lean` | `PhyslibExt.CondensedMatter.IsingModel.Peierls` |
| `Atlas/StatisticalMechanics/Code/Ising/PeierlsClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.PeierlsConnectedCount` |
| `Atlas/StatisticalMechanics/Code/Ising/PeierlsContourClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.PeierlsOriginClusters` |
| `Atlas/StatisticalMechanics/Code/Ising/PeierlsContourCount.lean` | `PhyslibExt.CondensedMatter.IsingModel.PeierlsContourCount` |
| `Atlas/StatisticalMechanics/Code/Ising/PeierlsFull.lean` | `PhyslibExt.CondensedMatter.IsingModel.PeierlsCriterion` |
| `Atlas/StatisticalMechanics/Code/Ising/PeierlsOuterClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.PeierlsHoleFree` |
| `Atlas/StatisticalMechanics/Code/Ising/PeierlsOuterContour.lean` | `PhyslibExt.CondensedMatter.IsingModel.PeierlsOuterContour` |
| `Atlas/StatisticalMechanics/Code/Ising/PeierlsUncond.lean` | `PhyslibExt.CondensedMatter.IsingModel.PeierlsContours` |
| `Atlas/StatisticalMechanics/Code/Ising/PlusStateDLR.lean` | `PhyslibExt.CondensedMatter.IsingModel.PlusStateDLR` |
| `Atlas/StatisticalMechanics/Code/Ising/PlusStateTI.lean` | `PhyslibExt.CondensedMatter.IsingModel.PlusStateTI` |
| `Atlas/StatisticalMechanics/Code/Ising/PlusStateTIClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.PlusStateTICylinder` |
| `Atlas/StatisticalMechanics/Code/Ising/Pressure.lean` | `PhyslibExt.CondensedMatter.IsingModel.Pressure` |
| `Atlas/StatisticalMechanics/Code/Ising/PressureBCIndep.lean` | `PhyslibExt.CondensedMatter.IsingModel.PressureBCIndep` |
| `Atlas/StatisticalMechanics/Code/Ising/PressureConvex.lean` | `PhyslibExt.CondensedMatter.IsingModel.PressureConvex` |
| `Atlas/StatisticalMechanics/Code/Ising/PressureFull.lean` | `PhyslibExt.CondensedMatter.IsingModel.PressureSummary` |
| `Atlas/StatisticalMechanics/Code/Ising/PressureSurfaceVolume.lean` | `PhyslibExt.CondensedMatter.IsingModel.PressureSurfaceVolume` |
| `Atlas/StatisticalMechanics/Code/Ising/TIChoquetClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.TailEventsErgodic` |
| `Atlas/StatisticalMechanics/Code/Ising/Transition.lean` | `PhyslibExt.CondensedMatter.IsingModel.Transition` |
| `Atlas/StatisticalMechanics/Code/Ising/TransitionAssembly.lean` | `PhyslibExt.CondensedMatter.IsingModel.TransitionAssembly` |
| `Atlas/StatisticalMechanics/Code/Ising/TransitionFK.lean` | `PhyslibExt.CondensedMatter.IsingModel.TransitionFK` |
| `Atlas/StatisticalMechanics/Code/Ising/TransitionRegime.lean` | `PhyslibExt.CondensedMatter.IsingModel.TransitionRegime` |
| `Atlas/StatisticalMechanics/Code/Ising/TransitionUncond.lean` | `PhyslibExt.CondensedMatter.IsingModel.TransitionPcLtOne` |
| `Atlas/StatisticalMechanics/Code/Ising/TwoReplica.lean` | `PhyslibExt.CondensedMatter.IsingModel.TwoReplica` |
| `Atlas/StatisticalMechanics/Code/Ising/TwoReplicaWeighted.lean` | `PhyslibExt.CondensedMatter.IsingModel.TwoReplicaWeighted` |
| `Atlas/StatisticalMechanics/Code/IsingFK/BetacPc.lean` | `PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.BetacPc` |
| `Atlas/StatisticalMechanics/Code/IsingFK/Coloring.lean` | `PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.Coloring` |
| `Atlas/StatisticalMechanics/Code/IsingFK/CorrelationMonotone.lean` | `PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.CorrelationMonotone` |
| `Atlas/StatisticalMechanics/Code/IsingFK/EsInfinite.lean` | `PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.EsInfinite` |
| `Atlas/StatisticalMechanics/Code/IsingFK/EsLatticeBridge.lean` | `PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.EsLatticeBridge` |
| `Atlas/StatisticalMechanics/Code/IsingFK/EsWired.lean` | `PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.EsWired` |
| `Atlas/StatisticalMechanics/Code/IsingFK/FvES.lean` | `PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.FvES` |
| `Atlas/StatisticalMechanics/Code/IsingFK/HisingBoxClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.BoxMagnetization` |
| `Atlas/StatisticalMechanics/Code/IsingFK/IsingBoxEncoding.lean` | `PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.IsingBoxEncoding` |
| `Atlas/StatisticalMechanics/Code/IsingFK/MagPercoIdBox.lean` | `PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.MagPercoIdBox` |
| `Atlas/StatisticalMechanics/Code/IsingFK/MagnetizationCorrespondence.lean` | `PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.MagnetizationCorrespondence` |
| `Atlas/StatisticalMechanics/Code/IsingFK/MagnetizationFK.lean` | `PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.MagnetizationFK` |
| `Atlas/StatisticalMechanics/Code/IsingFK/PcUpperAllDimensions.lean` | `PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.PcUpperAllDimensions` |
| `Atlas/StatisticalMechanics/Code/IsingFK/PcUpperPeierls.lean` | `PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.PcUpperPeierls` |
| `Atlas/StatisticalMechanics/Code/IsingFK/Q2.lean` | `PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.Q2` |
| `Atlas/StatisticalMechanics/Code/Lattice/ClusterBoundaryRecovery.lean` | `PhyslibExt.CondensedMatter.IsingModel.Peierls.ClusterBoundaryRecovery` |
| `Atlas/StatisticalMechanics/Code/Lattice/ClusterContourBijection.lean` | `PhyslibExt.CondensedMatter.IsingModel.Peierls.ClusterContourBijection` |
| `Atlas/StatisticalMechanics/Code/Lattice/ContourCountInjection.lean` | `PhyslibExt.CondensedMatter.IsingModel.Peierls.ContourCountInjection` |
| `Atlas/StatisticalMechanics/Code/Lattice/ContourEncodingClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.Peierls.AnchoredBoundaryWalk` |
| `Atlas/StatisticalMechanics/Code/Lattice/ContourSubsetCount.lean` | `PhyslibExt.CondensedMatter.IsingModel.Peierls.ContourSubsetCount` |
| `Atlas/StatisticalMechanics/Code/Lattice/PeierlsAnchorEncode.lean` | `PhyslibExt.CondensedMatter.IsingModel.Peierls.PeierlsAnchorEncode` |
| `Atlas/StatisticalMechanics/Code/Lattice/PeierlsBoundaryConnected.lean` | `PhyslibExt.CondensedMatter.IsingModel.Peierls.PeierlsBoundaryConnected` |
| `Atlas/StatisticalMechanics/Code/Lattice/PeierlsContourClose2.lean` | `PhyslibExt.CondensedMatter.IsingModel.Peierls.DualCircuitDecoding` |
| `Atlas/StatisticalMechanics/Code/Lattice/PeierlsContourFinal.lean` | `PhyslibExt.CondensedMatter.IsingModel.Peierls.ComponentEulerCircuit` |
| `Atlas/StatisticalMechanics/Code/Lattice/PeierlsEulerParity.lean` | `PhyslibExt.CondensedMatter.IsingModel.Peierls.PeierlsEulerParity` |
| `Atlas/StatisticalMechanics/Code/Lattice/PeierlsHoleFreeBoundary.lean` | `PhyslibExt.CondensedMatter.IsingModel.Peierls.PeierlsHoleFreeBoundary` |
| `Atlas/StatisticalMechanics/Code/Lattice/PeierlsSingleCircuit.lean` | `PhyslibExt.CondensedMatter.IsingModel.Peierls.PeierlsSingleCircuit` |
| `Atlas/StatisticalMechanics/Code/Onsager/AugmentedTurnCancellation.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.AugmentedTurnCancellation` |
| `Atlas/StatisticalMechanics/Code/Onsager/BlockCirculant.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.BlockCirculant` |
| `Atlas/StatisticalMechanics/Code/Onsager/BlockCirculant2D.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.BlockCirculant2D` |
| `Atlas/StatisticalMechanics/Code/Onsager/CoeffMatch.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.EvenSubgraphCycles` |
| `Atlas/StatisticalMechanics/Code/Onsager/CriticalIntegrability.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.CriticalIntegrability` |
| `Atlas/StatisticalMechanics/Code/Onsager/CriticalPoint.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.CriticalPoint` |
| `Atlas/StatisticalMechanics/Code/Onsager/CriticalTransfer.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.CriticalTransfer` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationCoefficientAssembly.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationCycleRemoval` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationCycleExponent.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationCycleExponent` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationCycleWeight.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationCycleWeight` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationCycles.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationCycles` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationEdgeClassification.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationEdgeClassification` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationEdgeComponent.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationEdgeComponent` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationEmbedding.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationEmbedding` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationEmbeddingDisjoint.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationEmbeddingDisjoint` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationEmbeddingTurns.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationEmbeddingTurns` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationExternalDeletion.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationExternalDeletion` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationFormalAssembly.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationFormalToSpin` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationFormalClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationRepeatedEdge` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationFormalCoefficient.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationFormalCoefficient` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationFormalEval.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationFormalEval` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationFormalEvalAlgebra.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationFormalEvalAlgebra` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationFormalMultiaffine.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationFormalMultiaffine` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationFormalSeries.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationFormalSeries` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationFormalSquarefree.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationFormalSquarefree` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationFormalSupport.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationFormalSupport` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationInternalEndpoint.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationInternalEndpoint` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationInternalMiddle.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationInternalMiddle` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationLoopClassification.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationLoopClassification` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationLoopWalk.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationLoopWalk` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationMiddleAffine.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationMiddleAffine` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationMiddleBalanced.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationMiddleBalanced` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationMiddleCancellation.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationMiddleCancellation` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationSpinGauge.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationSpinGauge` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationSum.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationSum` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationTransitionWalk.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationTransitionWalk` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationTransitionWeights.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationTransitionWeights` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationTurnTransfer.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationTurnTransfer` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationWalkExtract.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationWalkExtract` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationWalkHomology.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationWalkHomology` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationWalkSign.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationWalkSign` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationWalkTransition.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationWalkTransition` |
| `Atlas/StatisticalMechanics/Code/Onsager/DecorationWeighted.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationWeighted` |
| `Atlas/StatisticalMechanics/Code/Onsager/DetLoopExpansion.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DetLoopExpansion` |
| `Atlas/StatisticalMechanics/Code/Onsager/DetWalkExp.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.DetWalkExp` |
| `Atlas/StatisticalMechanics/Code/Onsager/FinalAssembly.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.FreeEnergyOfSpinKacWard` |
| `Atlas/StatisticalMechanics/Code/Onsager/FirstReturnScale.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.FirstReturnScale` |
| `Atlas/StatisticalMechanics/Code/Onsager/FreeEnergy.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.FreeEnergy` |
| `Atlas/StatisticalMechanics/Code/Onsager/HighTemp.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.HighTemp` |
| `Atlas/StatisticalMechanics/Code/Onsager/IntegrandLimit.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.IntegrandLimit` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWDetLimit.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWDetLimit` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWEdgeScale.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWEdgeScale` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWFourier.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWFourier` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWLemma5.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWLemma5` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWLoopWeight.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWLoopWeight` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWMultiaffine.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWMultiaffine` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWMultiaffineBounded.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWMultiaffineBounded` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWPhaseLemma5.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWPhaseLemma5` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWPhaseLoops.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWPhaseLoops` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWSpectral.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWSpectral` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWSpinFourier.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWSpinFourier` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWWeighted.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWWeighted` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWWeightedBounds.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWWeightedBounds` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWWeightedBuckets.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWWeightedBuckets` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWWeightedCancellation.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWWeightedCancellation` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWWeightedDeletion.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWWeightedDeletion` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWWeightedHomology.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWWeightedHomology` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWWeightedLemma5.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWWeightedLemma5` |
| `Atlas/StatisticalMechanics/Code/Onsager/KWZeroEdge.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.KWZeroEdge` |
| `Atlas/StatisticalMechanics/Code/Onsager/MvSeriesAnalyticUniqueness.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.MvSeriesAnalyticUniqueness` |
| `Atlas/StatisticalMechanics/Code/Onsager/Onsanger.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.OnsagerFormula` |
| `Atlas/StatisticalMechanics/Code/Onsager/PeriodicTurnClosure.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.PeriodicTurnClosure` |
| `Atlas/StatisticalMechanics/Code/Onsager/Pressure.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.Pressure` |
| `Atlas/StatisticalMechanics/Code/Onsager/RiemannPeriodic.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.RiemannPeriodic` |
| `Atlas/StatisticalMechanics/Code/Onsager/RiemannPeriodic2D.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.RiemannPeriodic2D` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanAssembly1.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanLoopSplit` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanAssembly2.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanLoopReversal` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanAssembly3.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanDetFactor` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanBucketCancellation.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanBucketCancellation` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanConvergence.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanConvergence` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanFactor.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanFactor` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanGenericCancellation.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanGenericCancellation` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanHlam.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanFirstReturnFactor` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanLemma4.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanOrbitSum` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanLemma4Return.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanFirstReturn` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanLemma5.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanLemma5` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanListSeries.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanListSeries` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanLoop.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanLoop` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanPhaseAssembly.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanProductFormula` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanReroot.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanReroot` |
| `Atlas/StatisticalMechanics/Code/Onsager/ShermanSplit.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanSplit` |
| `Atlas/StatisticalMechanics/Code/Onsager/SpinAssembly.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.SpinKacWardResidue` |
| `Atlas/StatisticalMechanics/Code/Onsager/SpinCharacter.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.SpinCharacter` |
| `Atlas/StatisticalMechanics/Code/Onsager/SpinCoefficientInduction.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.SpinCoefficientInduction` |
| `Atlas/StatisticalMechanics/Code/Onsager/SpinCoefficientTarget.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.SpinCoefficientTarget` |
| `Atlas/StatisticalMechanics/Code/Onsager/SpinPolynomial.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.SpinPolynomial` |
| `Atlas/StatisticalMechanics/Code/Onsager/SpinWeightedAffine.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.SpinWeightedAffine` |
| `Atlas/StatisticalMechanics/Code/Onsager/SpinWeightedBase.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.SpinWeightedBase` |
| `Atlas/StatisticalMechanics/Code/Onsager/SpinWeightedRecurrence.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.SpinWeightedRecurrence` |
| `Atlas/StatisticalMechanics/Code/Onsager/SpinWeightedTarget.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.SpinWeightedTarget` |
| `Atlas/StatisticalMechanics/Code/Onsager/StateWeightedDeletion.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.StateWeightedDeletion` |
| `Atlas/StatisticalMechanics/Code/Onsager/SymbolDet.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.SymbolDet` |
| `Atlas/StatisticalMechanics/Code/Onsager/Torus.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.Torus` |
| `Atlas/StatisticalMechanics/Code/Onsager/TorusContractibleLoop.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusContractibleLoop` |
| `Atlas/StatisticalMechanics/Code/Onsager/TorusDecoration.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusDecoration` |
| `Atlas/StatisticalMechanics/Code/Onsager/TorusIntersection.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusIntersection` |
| `Atlas/StatisticalMechanics/Code/Onsager/TorusLoopCharacter.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusLoopCharacter` |
| `Atlas/StatisticalMechanics/Code/Onsager/TorusLoopHomology.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusLoopHomology` |
| `Atlas/StatisticalMechanics/Code/Onsager/TorusPeriodicLift.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusPeriodicLift` |
| `Atlas/StatisticalMechanics/Code/Onsager/TorusPrimitiveWinding.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusPrimitiveWinding` |
| `Atlas/StatisticalMechanics/Code/Onsager/TorusSpinSectors.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusSpinSectors` |
| `Atlas/StatisticalMechanics/Code/Onsager/TracePowWalk.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.TracePowWalk` |
| `Atlas/StatisticalMechanics/Code/Onsager/TrivalentCycles.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.TrivalentCycles` |
| `Atlas/StatisticalMechanics/Code/Onsager/TurnReversal.lean` | `PhyslibExt.CondensedMatter.IsingModel.Onsager.TurnReversal` |
| `Atlas/StatisticalMechanics/Code/Percolation/BKUniqueness2.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeaneZeroOrOne` |
| `Atlas/StatisticalMechanics/Code/Percolation/BurtonKeaneErgodic.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeaneErgodic` |
| `Atlas/StatisticalMechanics/Code/Percolation/BurtonKeaneMerge.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeaneMerge` |
| `Atlas/StatisticalMechanics/Code/Percolation/BurtonKeaneUniqueness.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeaneUniqueness` |
| `Atlas/StatisticalMechanics/Code/Percolation/PcUpperViaFK.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PcUpperViaFK` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABClusterCondition.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABClusterCondition` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABCouplingReindex.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABCouplingReindex` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABFieldDeriv.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABFieldDeriv` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABFiniteAssembly.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABFiniteGraph` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABFiniteSymmetry.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABFiniteSymmetry` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABGhostInfluence.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABGhostInfluence` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABGhostRegularity.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABGhostRegularity` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABInequalities.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABInequalities` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABInequalitiesFull.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABPivotalFirstExit` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABInfiniteGhost.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABInfiniteGhost` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABLatticeUnconditional.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABHypercubic` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABPhysicalDeriv.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABPhysicalDeriv` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABThermodynamicPassage.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABThermodynamicPassage` |
| `Atlas/StatisticalMechanics/Code/Sharpness/AizenmanBarsky.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.AizenmanBarsky` |
| `Atlas/StatisticalMechanics/Code/Sharpness/AizenmanBarskyUncond.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABPivotalBounds` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneProps.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.BackboneProps` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackbonePropsFull.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.BackboneDecomposition` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BcEqIsing.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.BcEqIsing` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BetaReparam.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.BetaReparam` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BkCriterion.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.BkCriterion` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BkCriterionFull.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.BkFirstExit` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BkCriterionInfinite.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.BkLattice` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BkCriterionInhom.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.BkInhomogeneous` |
| `Atlas/StatisticalMechanics/Code/Sharpness/CToOne.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.BoxMagnetizationRatio` |
| `Atlas/StatisticalMechanics/Code/Sharpness/CToOneLattice.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.BoxMagnetizationRatioLattice` |
| `Atlas/StatisticalMechanics/Code/Sharpness/Claim1IsingComplete.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ClusterLowerBound` |
| `Atlas/StatisticalMechanics/Code/Sharpness/Claim1IsingFull.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.MultigraphClusterSwitching` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ClaimIsing.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.CurrentSplitting` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ClaimIsingFull.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ClusterFactorization` |
| `Atlas/StatisticalMechanics/Code/Sharpness/CurrentRep.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.CurrentRep` |
| `Atlas/StatisticalMechanics/Code/Sharpness/DeltaBound.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.DeltaBound` |
| `Atlas/StatisticalMechanics/Code/Sharpness/DeltaRewrite.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.DeltaRewrite` |
| `Atlas/StatisticalMechanics/Code/Sharpness/DeltaRewriteDichotomy.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.DeltaRewriteDichotomy` |
| `Atlas/StatisticalMechanics/Code/Sharpness/EpsToZero.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.BoundaryErrorLimit` |
| `Atlas/StatisticalMechanics/Code/Sharpness/EpsToZeroLattice.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.BoundaryErrorLattice` |
| `Atlas/StatisticalMechanics/Code/Sharpness/FieldGhostDict.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.FieldGhostDict` |
| `Atlas/StatisticalMechanics/Code/Sharpness/FluxEdgeCopyBridge.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.EdgeCopyEncoding` |
| `Atlas/StatisticalMechanics/Code/Sharpness/FluxEdgeCopyDischarge.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.SwitchingGap` |
| `Atlas/StatisticalMechanics/Code/Sharpness/GHSConcavity.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.GHSConcavity` |
| `Atlas/StatisticalMechanics/Code/Sharpness/GHSFull.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.MagnetizationFieldDeriv` |
| `Atlas/StatisticalMechanics/Code/Sharpness/GHSUnconditional.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.GHSInequality` |
| `Atlas/StatisticalMechanics/Code/Sharpness/GhostCurrentRep.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.GhostCurrentRep` |
| `Atlas/StatisticalMechanics/Code/Sharpness/HcovAssembly.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.BetaDerivCurrent` |
| `Atlas/StatisticalMechanics/Code/Sharpness/HighTempPlusBox.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.HighTempPlusBox` |
| `Atlas/StatisticalMechanics/Code/Sharpness/HighTempSimon.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.HighTempSimon` |
| `Atlas/StatisticalMechanics/Code/Sharpness/HighTempSources.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.HighTempSources` |
| `Atlas/StatisticalMechanics/Code/Sharpness/HighTempSwitching.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.HighTempSwitching` |
| `Atlas/StatisticalMechanics/Code/Sharpness/HighTempVertexField.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.HighTempVertexField` |
| `Atlas/StatisticalMechanics/Code/Sharpness/IsingExponentialPlus.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.IsingExponentialPlus` |
| `Atlas/StatisticalMechanics/Code/Sharpness/IsingMagnetizationZero.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.IsingMagnetizationZero` |
| `Atlas/StatisticalMechanics/Code/Sharpness/IsingSharpness.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.AbstractSharpness` |
| `Atlas/StatisticalMechanics/Code/Sharpness/IsingSharpnessFull.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.SimonLiebSelfImprovement` |
| `Atlas/StatisticalMechanics/Code/Sharpness/IsingSharpnessUnconditional.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.IsingSharpnessTheorem` |
| `Atlas/StatisticalMechanics/Code/Sharpness/IsingSusceptibilityPlus.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.IsingSusceptibilityPlus` |
| `Atlas/StatisticalMechanics/Code/Sharpness/MeanfieldIsing.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.MeanfieldIsing` |
| `Atlas/StatisticalMechanics/Code/Sharpness/MeanfieldIsingFinite.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.MeanfieldIsingFinite` |
| `Atlas/StatisticalMechanics/Code/Sharpness/MeanfieldIsingFull.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.MeanfieldLimit` |
| `Atlas/StatisticalMechanics/Code/Sharpness/MeanfieldIsingIntegrated.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.MeanfieldIsingIntegrated` |
| `Atlas/StatisticalMechanics/Code/Sharpness/MeanfieldIsingMass.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.MeanfieldIsingMass` |
| `Atlas/StatisticalMechanics/Code/Sharpness/MeanfieldIsingPlusBridge.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.MeanfieldIsingPlusBridge` |
| `Atlas/StatisticalMechanics/Code/Sharpness/MeanfieldIsingState.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.MeanfieldIsingState` |
| `Atlas/StatisticalMechanics/Code/Sharpness/MeanfieldPercoInhom.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.MeanfieldPercoInhom` |
| `Atlas/StatisticalMechanics/Code/Sharpness/MultiReplica.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.MultiReplica` |
| `Atlas/StatisticalMechanics/Code/Sharpness/PercoItems.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.PercolationMeanfield` |
| `Atlas/StatisticalMechanics/Code/Sharpness/PivotalFactorFull.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ConnWithinFactorization` |
| `Atlas/StatisticalMechanics/Code/Sharpness/RandomCurrent.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.RandomCurrent` |
| `Atlas/StatisticalMechanics/Code/Sharpness/SharpnessBeta.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.SharpnessBeta` |
| `Atlas/StatisticalMechanics/Code/Sharpness/Simon.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Simon` |
| `Atlas/StatisticalMechanics/Code/Sharpness/SimonLieb.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.SimonLieb` |
| `Atlas/StatisticalMechanics/Code/Sharpness/SimonPlusLimit.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.SimonPlusLimit` |
| `Atlas/StatisticalMechanics/Code/Sharpness/Switching.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Switching` |
| `Atlas/StatisticalMechanics/Code/Sharpness/SwitchingCovariance.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.SwitchingCovariance` |
| `Atlas/StatisticalMechanics/Code/Sharpness/SwitchingDichotomy.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.SwitchingDichotomy` |
| `Atlas/StatisticalMechanics/Code/Sharpness/TildeBc.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.TildeBc` |
| `Atlas/StatisticalMechanics/Code/Sharpness/TwoReplica.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.TwoReplica` |
| `Atlas/StatisticalMechanics/Code/Sharpness/WeightedFieldGhost.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.WeightedFieldGhost` |
| `Atlas/StatisticalMechanics/Code/Walls/fkc_rqbdd.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BoxFreeEnergyBound` |
| `Atlas/StatisticalMechanics/Code/Walls/fkc_rqbulkfraction.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.EdgePartitionFunction` |
| `Atlas/StatisticalMechanics/Code/Walls/fkc_rqvanhove.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BoxVanHoveLimit` |
| `Atlas/StatisticalMechanics/Code/Walls/gc4_concavitysharpness.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.MagnetizationConcavity` |
| `Atlas/StatisticalMechanics/Code/Walls/gc_core.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.GHSSignCondition` |
| `Atlas/StatisticalMechanics/Code/Walls/gc_ergrep.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.CurrentRepZeroField` |
| `Atlas/StatisticalMechanics/Code/Walls/ghc_twicediff.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.MagnetizationSmooth` |
| `Atlas/StatisticalMechanics/Code/Walls/ghc_urselleqgap.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.UrsellGap` |
| `Atlas/StatisticalMechanics/Code/Walls/ghysupermult.lean` | `PhyslibExt.CondensedMatter.IsingModel.EdgeRemovalSupermult` |

## MathlibExt (second round)

The second round ported the mathematics and computer science that the physics remainder depends
on, together with the modules they need. Duplicate and vacuous declarations were removed during the
port. Several ported modules state conditional results or record refutations; their module docs
say exactly what is proved.

| Source file | Module |
| --- | --- |
| `Atlas/StatisticalMechanics/Code/Foundations/AeTailInvariant.lean` | `MathlibExt.Probability.Configuration.AeTailInvariant` |
| `Atlas/StatisticalMechanics/Code/Foundations/Birkhoff.lean` | `MathlibExt.Dynamics.Ergodic.MaximalBirkhoff` |
| `Atlas/StatisticalMechanics/Code/Foundations/BirkhoffErgodic.lean` | `MathlibExt.Dynamics.Ergodic.BirkhoffErgodic` |
| `Atlas/StatisticalMechanics/Code/Foundations/EqualFiberHall.lean` | `MathlibExt.Combinatorics.Hall.EqualFiber` |
| `Atlas/StatisticalMechanics/Code/Foundations/ErgodicStructure.lean` | `MathlibExt.Dynamics.Ergodic.ErgodicStructure` |
| `Atlas/StatisticalMechanics/Code/Foundations/FiniteBidegreeHall.lean` | `MathlibExt.Combinatorics.Hall.FiniteBidegree` |
| `Atlas/StatisticalMechanics/Code/Foundations/FiniteNonnegativeMatrixRate.lean` | `MathlibExt.Analysis.Matrix.FiniteNonnegativeMatrixRate` |
| `Atlas/StatisticalMechanics/Code/Foundations/FractionalHall.lean` | `MathlibExt.Combinatorics.Hall.Fractional` |
| `Atlas/StatisticalMechanics/Code/Foundations/TailSpecification.lean` | `MathlibExt.Probability.Configuration.TailSpecification` |
| `Atlas/StatisticalMechanics/Code/Foundations/WeightedFiniteInjection.lean` | `MathlibExt.Algebra.BigOperators.WeightedFiniteInjection` |
| `Atlas/StatisticalMechanics/Code/Inequalities/BoxDownCompClose.lean` | `MathlibExt.Probability.CorrelationInequalities.BoxDownCompressionCounterexample` |
| `Atlas/StatisticalMechanics/Code/Inequalities/PerOrbitCardClose.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerOrbitSlab` |
| `Atlas/StatisticalMechanics/Code/Inequalities/Reimer2000Close.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerSwapInjection` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerButterflyInjClose.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerButterflyCounterexample` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerButterflyMonoRefute.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerButterflyMonoRefute` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerCompressionClose.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerCompressionMarginals` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerDoubleCoverClose.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerButterflyDoubleCover` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerIterationClose.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerSymmetricBoxCompression` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerPairWitnessClose.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerWeightInjection` |
| `Atlas/StatisticalMechanics/Code/Inequalities/ReimerSwapInjClose.lean` | `MathlibExt.Probability.CorrelationInequalities.ReimerOrbitCount` |
| `Atlas/StatisticalMechanics/Code/Lattice/AnchoredCycleClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.ExitOrbitAnchoredCycle` |
| `Atlas/StatisticalMechanics/Code/Lattice/ArcExteriorClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.ReachesExteriorConnected` |
| `Atlas/StatisticalMechanics/Code/Lattice/ArcMonotonise.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.CrossingVisitsRows` |
| `Atlas/StatisticalMechanics/Code/Lattice/ArcNoSeparation.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OffSupportConnected` |
| `Atlas/StatisticalMechanics/Code/Lattice/BalanceContraction.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.CornerBalanceOrbit` |
| `Atlas/StatisticalMechanics/Code/Lattice/BalancePreservingContraction.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.CornerBalanceUnprobedSite` |
| `Atlas/StatisticalMechanics/Code/Lattice/BdEdgeMatchClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.BdEdgeMatchFinite` |
| `Atlas/StatisticalMechanics/Code/Lattice/CollaredWalkCrossing.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.CollaredWalkCrossing` |
| `Atlas/StatisticalMechanics/Code/Lattice/CrossArcThickClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.KingSeparationSECorner` |
| `Atlas/StatisticalMechanics/Code/Lattice/CycleLength.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.CycleLength` |
| `Atlas/StatisticalMechanics/Code/Lattice/EarContraction.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.EarContraction` |
| `Atlas/StatisticalMechanics/Code/Lattice/EarExistence.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.ExtremeCell` |
| `Atlas/StatisticalMechanics/Code/Lattice/EnclosedAreaWitness.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.EnclosedAreaWitness` |
| `Atlas/StatisticalMechanics/Code/Lattice/EscapeThickPointClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.KingSeparationSWCorner` |
| `Atlas/StatisticalMechanics/Code/Lattice/EscapeWallThickClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.KingSeparationBottomWall` |
| `Atlas/StatisticalMechanics/Code/Lattice/ExitDartsOrbit.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.ExitDartsOrbit` |
| `Atlas/StatisticalMechanics/Code/Lattice/ExteriorConnected.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.ExteriorConnected` |
| `Atlas/StatisticalMechanics/Code/Lattice/ExteriorConnectedDischarge.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.ExteriorWindingWitness` |
| `Atlas/StatisticalMechanics/Code/Lattice/ExteriorCoveredClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.RightStep` |
| `Atlas/StatisticalMechanics/Code/Lattice/ExteriorDodgeClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.RightStepCounterexample` |
| `Atlas/StatisticalMechanics/Code/Lattice/FacialSurjectivity.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.FacialSurjectivity` |
| `Atlas/StatisticalMechanics/Code/Lattice/FacialSurjectivityProve.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.FacialDartSetsJordan` |
| `Atlas/StatisticalMechanics/Code/Lattice/FiniteComplementConnected.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.FarLeftWalk` |
| `Atlas/StatisticalMechanics/Code/Lattice/GaussBonnet.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.GaussBonnet` |
| `Atlas/StatisticalMechanics/Code/Lattice/GaussBonnetEar.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitFaceCount` |
| `Atlas/StatisticalMechanics/Code/Lattice/GlobalThickPointClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.KingSeparationRunEnd` |
| `Atlas/StatisticalMechanics/Code/Lattice/InsideCoveringClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OffWalkInducedGraph` |
| `Atlas/StatisticalMechanics/Code/Lattice/InterfaceConnectedBuild.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitEdgeTransport` |
| `Atlas/StatisticalMechanics/Code/Lattice/InterfaceConnectedGlobal.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitKingConnected` |
| `Atlas/StatisticalMechanics/Code/Lattice/InterfaceConnectedProof.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.InterfaceConnectedSingleton` |
| `Atlas/StatisticalMechanics/Code/Lattice/InteriorOrientation.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.InteriorOrientation` |
| `Atlas/StatisticalMechanics/Code/Lattice/InteriorWindingClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.FjordInteriorDisconnected` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanConvexBox.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.CrossingColumnArc` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanInteriorLib.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OffSupportInterior` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanOrbitCycle.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.KingSaturatedOrbitJordan` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanSeparationClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanSeparationConditional` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanSeparationFull.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.RayParityBdEdgeMatch` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanSeparationProof.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitTailWindingWitness` |
| `Atlas/StatisticalMechanics/Code/Lattice/JordanStripInduction.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.RowArcSeparatingSet` |
| `Atlas/StatisticalMechanics/Code/Lattice/KingDescentAgnosticClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.KingDescentStepCounterexample` |
| `Atlas/StatisticalMechanics/Code/Lattice/KingFacts.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.KingFacts` |
| `Atlas/StatisticalMechanics/Code/Lattice/KingInteriorFloodClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.KingInteriorDescent` |
| `Atlas/StatisticalMechanics/Code/Lattice/KingNoSeparationClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.KingSeparationThickPoint` |
| `Atlas/StatisticalMechanics/Code/Lattice/KingSegmentDownClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.KingSegmentDownCounterexample` |
| `Atlas/StatisticalMechanics/Code/Lattice/KingStepConnectClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.KingSeparation` |
| `Atlas/StatisticalMechanics/Code/Lattice/LeafRemovableClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.LeafInsertionCounterexample` |
| `Atlas/StatisticalMechanics/Code/Lattice/LeftFenceAnchor.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.LeftFenceAnchor` |
| `Atlas/StatisticalMechanics/Code/Lattice/LexMinOrientation.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.LexMinOrientation` |
| `Atlas/StatisticalMechanics/Code/Lattice/MatchedConnectivityInterior.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.KingInteriorConnectivity` |
| `Atlas/StatisticalMechanics/Code/Lattice/OrbitCoversBoundary.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitCoversBoundary` |
| `Atlas/StatisticalMechanics/Code/Lattice/OrbitFillsWindingProof.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitFillsWinding` |
| `Atlas/StatisticalMechanics/Code/Lattice/OrbitSeparatesProof.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitWindingSeparates` |
| `Atlas/StatisticalMechanics/Code/Lattice/OrbitWindingRevMatchProof.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitWindingRevMatch` |
| `Atlas/StatisticalMechanics/Code/Lattice/OuterBoundarySingle.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitSeparates` |
| `Atlas/StatisticalMechanics/Code/Lattice/OutsideConnected.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OffWalkExteriorEscape` |
| `Atlas/StatisticalMechanics/Code/Lattice/OutsideCoveringClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.BeaconFloodFill` |
| `Atlas/StatisticalMechanics/Code/Lattice/OutsideReachesClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OffSupportExteriorCovered` |
| `Atlas/StatisticalMechanics/Code/Lattice/PeierlsCycleClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.KingSeparationCycle` |
| `Atlas/StatisticalMechanics/Code/Lattice/RayAlternation.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.RayAlternation` |
| `Atlas/StatisticalMechanics/Code/Lattice/RowLinkedClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.RowLinkedDescent` |
| `Atlas/StatisticalMechanics/Code/Lattice/SegmentDownClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.SegmentDownCounterexample` |
| `Atlas/StatisticalMechanics/Code/Lattice/StarHullFinite.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.StarHullFinite` |
| `Atlas/StatisticalMechanics/Code/Lattice/StarHullPeriod.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.StarHullPeriod` |
| `Atlas/StatisticalMechanics/Code/Lattice/StarHullTurning.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.ConvexCornerCut` |
| `Atlas/StatisticalMechanics/Code/Lattice/StarHullUmlaufsatz.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.StarHullUmlaufsatz` |
| `Atlas/StatisticalMechanics/Code/Lattice/StarHullWinding.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.StarHullWinding` |
| `Atlas/StatisticalMechanics/Code/Lattice/StraightWalk.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.StraightWalk` |
| `Atlas/StatisticalMechanics/Code/Lattice/TotalTurnFour.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.TotalTurnFour` |
| `Atlas/StatisticalMechanics/Code/Lattice/TreeNonBridgeProve.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.NonCutSiteInsertion` |
| `Atlas/StatisticalMechanics/Code/Lattice/UmlaufsatzBaseCases.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.UmlaufsatzBaseCases` |
| `Atlas/StatisticalMechanics/Code/Lattice/UmlaufsatzClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.UmlaufsatzRotation` |
| `Atlas/StatisticalMechanics/Code/Lattice/UmlaufsatzEar.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.UmlaufsatzEar` |
| `Atlas/StatisticalMechanics/Code/Lattice/WindingEarInduction.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.WindingEarInduction` |
| `Atlas/StatisticalMechanics/Code/Lattice/WindingPinchClose.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.FigureEightFourThin` |
| `Atlas/StatisticalMechanics/Code/Lattice/WindingWitness.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.WindingWitness` |
| `Atlas/StatisticalMechanics/Code/Lattice/WindingWitnessClose2.lean` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.ExitOrbitWinds` |
| `Atlas/StatisticalMechanics/Code/OSSS/BetaCMatch.lean` | `MathlibExt.Probability.OSSS.BetaCMatch` |
| `Atlas/StatisticalMechanics/Code/OSSS/BetaThresholdBound.lean` | `MathlibExt.Probability.OSSS.BetaThresholdBound` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpDiffIneq.lean` | `MathlibExt.Probability.OSSS.FKSharpDiffIneq` |
| `Atlas/StatisticalMechanics/Code/OSSS/Integration.lean` | `MathlibExt.Probability.OSSS.Integration` |
| `Atlas/StatisticalMechanics/Code/OSSS/IntegrationSubcritical.lean` | `MathlibExt.Probability.OSSS.IntegrationSubcritical` |
| `Atlas/StatisticalMechanics/Code/OSSS/IntegrationSubcriticalAssembly.lean` | `MathlibExt.Probability.OSSS.IntegrationSubcriticalAssembly` |
| `Atlas/StatisticalMechanics/Code/OSSS/Monotonic.lean` | `MathlibExt.Probability.OSSS.Monotonic` |
| `Atlas/StatisticalMechanics/Code/OSSS/RevealmentSum.lean` | `MathlibExt.Probability.OSSS.RevealmentSum` |
| `Atlas/StatisticalMechanics/Code/OSSS/RussoPrefactor.lean` | `MathlibExt.Probability.OSSS.RussoPrefactor` |
| `Atlas/StatisticalMechanics/Code/OSSS/WiredDenominatorArithmetic.lean` | `MathlibExt.Probability.OSSS.WiredDenominatorArithmetic` |
| `Atlas/StatisticalMechanics/Code/Percolation/ClusterDualContour.lean` | `MathlibExt.Probability.Percolation.DiscreteJordanSeparation` |
| `Atlas/StatisticalMechanics/Code/Percolation/DiscreteJordanSeparationFalse.lean` | `MathlibExt.Probability.Percolation.DiscreteJordanSeparationFalse` |
| `Atlas/StatisticalMechanics/Code/Percolation/DiscreteJordanSeparationFix.lean` | `MathlibExt.Probability.Percolation.DiscreteJordanSeparationVariant` |
| `Atlas/StatisticalMechanics/Code/Percolation/FarDartContour.lean` | `MathlibExt.Probability.Percolation.FarDartContour` |
| `Atlas/StatisticalMechanics/Code/Percolation/FiniteTreeTripod.lean` | `MathlibExt.Combinatorics.SimpleGraph.TreeTripod` |
| `Atlas/StatisticalMechanics/Code/Percolation/OutermostContour.lean` | `MathlibExt.Probability.Percolation.OutermostContour` |
| `Atlas/StatisticalMechanics/Code/Percolation/PcFarContour.lean` | `MathlibExt.Probability.Percolation.PcFarContour` |
| `Atlas/StatisticalMechanics/Code/Percolation/RussoFormula.lean` | `MathlibExt.Probability.Percolation.RussoFormula` |
| `Atlas/StatisticalMechanics/Code/Percolation/TreeExteriorAmalgam.lean` | `MathlibExt.Combinatorics.SimpleGraph.TreeExteriorAmalgam` |
| `Atlas/StatisticalMechanics/Code/Percolation/TreePercolation.lean` | `MathlibExt.Probability.Percolation.TreePercolation` |
| `Atlas/StatisticalMechanics/Code/Probability/AdaptiveFibreLower.lean` | `MathlibExt.Probability.OSSS.AdaptiveFibreLower` |
| `Atlas/StatisticalMechanics/Code/Probability/AdaptiveFibreStep.lean` | `MathlibExt.Probability.OSSS.AdaptiveFibreStep` |
| `Atlas/StatisticalMechanics/Code/Probability/BonamiVectorTwoPoint.lean` | `MathlibExt.Probability.Hypercontractivity.BonamiTensorStep` |
| `Atlas/StatisticalMechanics/Code/Probability/ContinuousFKG.lean` | `MathlibExt.Probability.CorrelationInequalities.ContinuousFKG` |
| `Atlas/StatisticalMechanics/Code/Probability/ContinuousFKGAdapter.lean` | `MathlibExt.Probability.CorrelationInequalities.ContinuousFKGAdapter` |
| `Atlas/StatisticalMechanics/Code/Probability/FiniteExponentialRateComparison.lean` | `MathlibExt.Probability.Hypercontractivity.FiniteExponentialRateComparison` |
| `Atlas/StatisticalMechanics/Code/Probability/FiniteWitnessInsertionIteration.lean` | `MathlibExt.Probability.Configuration.FiniteWitnessInsertionIteration` |
| `Atlas/StatisticalMechanics/Code/Probability/FiniteWitnessUnionBound.lean` | `MathlibExt.Probability.Configuration.FiniteWitnessUnionBound` |
| `Atlas/StatisticalMechanics/Code/Probability/HolleyFKG.lean` | `MathlibExt.Probability.CorrelationInequalities.HolleyFKG` |
| `Atlas/StatisticalMechanics/Code/Probability/MaxFlowMenger.lean` | `MathlibExt.Combinatorics.SimpleGraph.Menger.LinkageSeparator` |
| `Atlas/StatisticalMechanics/Code/Probability/MengerSplice.lean` | `MathlibExt.Combinatorics.SimpleGraph.Menger.MengerSplice` |
| `Atlas/StatisticalMechanics/Code/Probability/PBiasedHCLib.lean` | `MathlibExt.Probability.Hypercontractivity.PBiasedHCLib` |
| `Atlas/StatisticalMechanics/Code/Probability/RhoOptimiseEngine.lean` | `MathlibExt.Probability.Hypercontractivity.RhoOptimiseEngine` |
| `Atlas/StatisticalMechanics/Code/Probability/StrassenFinite.lean` | `MathlibExt.Probability.StochasticOrder.StrassenFiniteCoupling` |
| `Atlas/StatisticalMechanics/Code/Probability/TwoPointLSI.lean` | `MathlibExt.Probability.Hypercontractivity.TwoPointLSI` |
| `Atlas/StatisticalMechanics/Code/RSW/BoxCrossing.lean` | `MathlibExt.Probability.Percolation.RSW.BoxCrossing` |
| `Atlas/StatisticalMechanics/Code/RSW/Continuity.lean` | `MathlibExt.Probability.Percolation.RSW.Continuity` |
| `Atlas/StatisticalMechanics/Code/RSW/ExpDecayUpgrade.lean` | `MathlibExt.Probability.Percolation.RSW.ExpDecayUpgrade` |
| `Atlas/StatisticalMechanics/Code/RSW/OneArm.lean` | `MathlibExt.Probability.Percolation.RSW.OneArm` |
| `Atlas/StatisticalMechanics/Code/RSW/P4ImpliesP5.lean` | `MathlibExt.Probability.Percolation.RSW.P4ImpliesP5` |
| `Atlas/StatisticalMechanics/Code/RSW/P5Equivalences.lean` | `MathlibExt.Probability.Percolation.RSW.P5Equivalences` |
| `Atlas/StatisticalMechanics/Code/RSW/Push.lean` | `MathlibExt.Probability.Percolation.RSW.Push` |
| `Atlas/StatisticalMechanics/Code/RSW/Renorm.lean` | `MathlibExt.Probability.Percolation.RSW.Renorm` |
| `Atlas/StatisticalMechanics/Code/RSW/SelfDuality.lean` | `MathlibExt.Probability.Percolation.RSW.SelfDuality` |
| `Atlas/StatisticalMechanics/Code/RSW/StripCases.lean` | `MathlibExt.Probability.Percolation.RSW.StripCases` |
| `Atlas/StatisticalMechanics/Code/SLE/BrownianCompactCylinderIntersection.lean` | `MathlibExt.Probability.BrownianMotion.BrownianCompactCylinderIntersection` |
| `Atlas/StatisticalMechanics/Code/SLE/BrownianContinuousModification.lean` | `MathlibExt.Probability.BrownianMotion.BrownianContinuousModification` |
| `Atlas/StatisticalMechanics/Code/SLE/BrownianDyadicApproximation.lean` | `MathlibExt.Probability.BrownianMotion.BrownianDyadicApproximation` |
| `Atlas/StatisticalMechanics/Code/SLE/BrownianDyadicControl.lean` | `MathlibExt.Probability.BrownianMotion.BrownianDyadicControl` |
| `Atlas/StatisticalMechanics/Code/SLE/BrownianDyadicModulus.lean` | `MathlibExt.Probability.BrownianMotion.BrownianDyadicModulus` |
| `Atlas/StatisticalMechanics/Code/SLE/BrownianFiniteDimensional.lean` | `MathlibExt.Probability.BrownianMotion.BrownianFiniteDimensional` |
| `Atlas/StatisticalMechanics/Code/SLE/BrownianKolmogorovTail.lean` | `MathlibExt.Probability.BrownianMotion.BrownianKolmogorovTail` |
| `Atlas/StatisticalMechanics/Code/SLE/BrownianModificationLaw.lean` | `MathlibExt.Probability.BrownianMotion.BrownianModificationLaw` |
| `Atlas/StatisticalMechanics/Code/SLE/BrownianMomentBound.lean` | `MathlibExt.Probability.BrownianMotion.BrownianMomentBound` |
| `Atlas/StatisticalMechanics/Code/SLE/BrownianProductProcess.lean` | `MathlibExt.Probability.BrownianMotion.BrownianProductProcess` |
| `Atlas/StatisticalMechanics/Code/SLE/BrownianProjectiveContent.lean` | `MathlibExt.Probability.BrownianMotion.BrownianProjectiveContent` |
| `Atlas/StatisticalMechanics/Code/SLE/BrownianProjectiveExtension.lean` | `MathlibExt.Probability.BrownianMotion.BrownianProjectiveExtension` |
| `Atlas/StatisticalMechanics/Code/SLE/CanonicalBrownianLaw.lean` | `MathlibExt.Probability.BrownianMotion.CanonicalBrownianLaw` |
| `Atlas/StatisticalMechanics/Code/SLE/CanonicalBrownianSLE.lean` | `MathlibExt.Probability.BrownianMotion.CanonicalBrownianSLE` |
| `Atlas/StatisticalMechanics/Code/SLE/CapacityNonneg.lean` | `MathlibExt.Analysis.Complex.Loewner.CapacityNonneg` |
| `Atlas/StatisticalMechanics/Code/SLE/CapacityProps.lean` | `MathlibExt.Analysis.Complex.Loewner.CapacityProps` |
| `Atlas/StatisticalMechanics/Code/SLE/ChainCapacity.lean` | `MathlibExt.Analysis.Complex.Loewner.ChainCapacity` |
| `Atlas/StatisticalMechanics/Code/SLE/LoewnerCapacity.lean` | `MathlibExt.Analysis.Complex.Loewner.LoewnerCapacity` |
| `Atlas/StatisticalMechanics/Code/SLE/LoewnerHolomorphicDependence.lean` | `MathlibExt.Analysis.Complex.Loewner.LoewnerHolomorphicDependence` |
| `Atlas/StatisticalMechanics/Code/SLE/StandardBrownianLaw.lean` | `MathlibExt.Probability.BrownianMotion.StandardBrownianLaw` |
| `Atlas/StatisticalMechanics/Code/TwoDim/KestenCrossingDecay.lean` | `MathlibExt.Probability.Percolation.TwoDimensional.KestenCrossingDecay` |
| `Atlas/StatisticalMechanics/Code/TwoDim/KestenUncond.lean` | `MathlibExt.Probability.Percolation.TwoDimensional.KestenPcLeHalf` |
| `Atlas/StatisticalMechanics/Code/TwoDim/SelfDualDichotomy.lean` | `MathlibExt.Probability.Percolation.TwoDimensional.SelfDualDichotomy` |
| `Atlas/StatisticalMechanics/Code/TwoDim/SharpThreshold.lean` | `MathlibExt.Probability.Percolation.TwoDimensional.SharpThreshold` |
| `Atlas/StatisticalMechanics/Code/TwoDim/ZhangClose.lean` | `MathlibExt.Probability.Percolation.TwoDimensional.ZhangFourSides` |
| `Atlas/StatisticalMechanics/Code/TwoDim/ZhangLowerBound.lean` | `MathlibExt.Probability.Percolation.TwoDimensional.ZhangLowerBound` |
| `Atlas/StatisticalMechanics/Code/TwoDim/ZhangRotSymmetry.lean` | `MathlibExt.Probability.Percolation.TwoDimensional.ZhangRotSymmetry` |
| `Atlas/StatisticalMechanics/Code/Universality/BXPAllAspect.lean` | `MathlibExt.Probability.Percolation.Universality.BXPAllAspect` |
| `Atlas/StatisticalMechanics/Code/Universality/BXPFromRSW.lean` | `MathlibExt.Probability.Percolation.Universality.BXPFromRSW` |
| `Atlas/StatisticalMechanics/Code/Universality/BXPTransfer.lean` | `MathlibExt.Probability.Percolation.Universality.BXPTransfer` |
| `Atlas/StatisticalMechanics/Code/Universality/BoxArcConnectsClose.lean` | `MathlibExt.Probability.Percolation.Universality.FaceDualVCrossingRightCoast` |
| `Atlas/StatisticalMechanics/Code/Universality/BoxCrossingDichotomy.lean` | `MathlibExt.Probability.Percolation.Universality.BoxCrossingDichotomy` |
| `Atlas/StatisticalMechanics/Code/Universality/BoxCrossingDichotomyClose.lean` | `MathlibExt.Probability.Percolation.Universality.RotatedDualCounterexamples` |
| `Atlas/StatisticalMechanics/Code/Universality/CircuitReachClose.lean` | `MathlibExt.Probability.Percolation.Universality.FaceDualVCrossingArc` |
| `Atlas/StatisticalMechanics/Code/Universality/CoastlineAnchorClose.lean` | `MathlibExt.Probability.Percolation.Universality.FaceDualVCrossingPinnedAnchor` |
| `Atlas/StatisticalMechanics/Code/Universality/CoastlineContinuityClose.lean` | `MathlibExt.Probability.Percolation.Universality.FaceDualVCrossingAnchor` |
| `Atlas/StatisticalMechanics/Code/Universality/CrossingReflection.lean` | `MathlibExt.Probability.Percolation.Universality.CrossingReflection` |
| `Atlas/StatisticalMechanics/Code/Universality/CrossingTranslationInvariance.lean` | `MathlibExt.Probability.Percolation.Universality.CrossingTranslationInvariance` |
| `Atlas/StatisticalMechanics/Code/Universality/DualCircuitToWalk.lean` | `MathlibExt.Probability.Percolation.Universality.DualCircuitToWalk` |
| `Atlas/StatisticalMechanics/Code/Universality/DualCutToPath.lean` | `MathlibExt.Probability.Percolation.Universality.DualCutToPath` |
| `Atlas/StatisticalMechanics/Code/Universality/FaceDualDichotomy.lean` | `MathlibExt.Probability.Percolation.Universality.FaceDualDichotomy` |
| `Atlas/StatisticalMechanics/Code/Universality/FrameChangeIso.lean` | `MathlibExt.Probability.Percolation.Universality.FrameChangeIso` |
| `Atlas/StatisticalMechanics/Code/Universality/G3PercDualityFull.lean` | `MathlibExt.Probability.Percolation.Universality.DualConfigLaw` |
| `Atlas/StatisticalMechanics/Code/Universality/JordanExhaustivityClose.lean` | `MathlibExt.Probability.Percolation.Universality.LeftReachJordanSeparation` |
| `Atlas/StatisticalMechanics/Code/Universality/KestenAssembly.lean` | `MathlibExt.Probability.Percolation.Universality.KestenAssembly` |
| `Atlas/StatisticalMechanics/Code/Universality/KestenHalf.lean` | `MathlibExt.Probability.Percolation.Universality.KestenHalf` |
| `Atlas/StatisticalMechanics/Code/Universality/MengerBarrierClose.lean` | `MathlibExt.Probability.Percolation.Universality.FaceDualVCrossingFrontier` |
| `Atlas/StatisticalMechanics/Code/Universality/PlanarDualCutConnected.lean` | `MathlibExt.Probability.Percolation.Universality.PlanarDualCutConnected` |
| `Atlas/StatisticalMechanics/Code/Universality/PlanarMengerDualityClose.lean` | `MathlibExt.Probability.Percolation.Universality.FaceDualVCrossing` |
| `Atlas/StatisticalMechanics/Code/Universality/RCoastMengerClose.lean` | `MathlibExt.Probability.Percolation.Universality.FaceDualVCrossingRightCoastAll` |
| `Atlas/StatisticalMechanics/Code/Universality/RSWAspectInduction.lean` | `MathlibExt.Probability.Percolation.Universality.RSWAspectInduction` |
| `Atlas/StatisticalMechanics/Code/Universality/RSWBandBound.lean` | `MathlibExt.Probability.Percolation.Universality.RSWBandBound` |
| `Atlas/StatisticalMechanics/Code/Universality/RSWBxpAssembly.lean` | `MathlibExt.Probability.Percolation.Universality.RSWBxpAssembly` |
| `Atlas/StatisticalMechanics/Code/Universality/RSWConstantMaintenance.lean` | `MathlibExt.Probability.Percolation.Universality.RSWConstantMaintenance` |
| `Atlas/StatisticalMechanics/Code/Universality/RSWDualVCrossingClose.lean` | `MathlibExt.Probability.Percolation.Universality.DualCrossingFrameCounterexample` |
| `Atlas/StatisticalMechanics/Code/Universality/RSWSqrtTrick.lean` | `MathlibExt.Probability.Percolation.Universality.RSWSqrtTrick` |
| `Atlas/StatisticalMechanics/Code/Universality/STT.lean` | `MathlibExt.Probability.Percolation.Universality.STT` |
| `Atlas/StatisticalMechanics/Code/Universality/STTTransport.lean` | `MathlibExt.Probability.Percolation.Universality.STTTransport` |

## CSLibExt (second round)

| Source file | Module |
| --- | --- |
| `Atlas/StatisticalMechanics/Code/OSSS/Coding.lean` | `CSLibExt.Complexity.BooleanFunctions.Coding` |
| `Atlas/StatisticalMechanics/Code/OSSS/CovLowerBound.lean` | `CSLibExt.Complexity.BooleanFunctions.CovLowerBound` |
| `Atlas/StatisticalMechanics/Code/OSSS/DecisionTreeReindex.lean` | `CSLibExt.Complexity.BooleanFunctions.DecisionTreeReindex` |
| `Atlas/StatisticalMechanics/Code/OSSS/Revealment.lean` | `CSLibExt.Complexity.BooleanFunctions.Revealment` |
| `Atlas/StatisticalMechanics/Code/OSSS/RevealmentConstruction.lean` | `CSLibExt.Complexity.BooleanFunctions.RevealmentConstruction` |
| `Atlas/StatisticalMechanics/Code/OSSS/RevealmentCrossBox.lean` | `CSLibExt.Complexity.BooleanFunctions.RevealmentCrossBox` |
| `Atlas/StatisticalMechanics/Code/OSSS/SharpnessFK.lean` | `CSLibExt.Complexity.BooleanFunctions.SharpnessFK` |
| `Atlas/StatisticalMechanics/Code/OSSS/TreeComplete.lean` | `CSLibExt.Complexity.BooleanFunctions.TreeComplete` |
| `Atlas/StatisticalMechanics/Code/Probability/BKKKLLevel2.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.BKKKLLevel2` |
| `Atlas/StatisticalMechanics/Code/Probability/BKKKLLevel2Close.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.BKKKLLevel2Equivalences` |
| `Atlas/StatisticalMechanics/Code/Probability/BKKKLLevel2Final.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.BKKKLLevel2Fourier` |
| `Atlas/StatisticalMechanics/Code/Probability/BKKKLLevel2Prove.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.BKKKLLevel2VarGap` |
| `Atlas/StatisticalMechanics/Code/Probability/BKKKLMeanInfl.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.BKKKLMeanInfl` |
| `Atlas/StatisticalMechanics/Code/Probability/BKKKLTruncation.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.BKKKLTruncation` |
| `Atlas/StatisticalMechanics/Code/Probability/CoupledTensorizeClose.lean` | `CSLibExt.Complexity.BooleanFunctions.Hypercontractivity.CoupledTensorizeRefutations` |
| `Atlas/StatisticalMechanics/Code/Probability/CoupledTensorizeProve.lean` | `CSLibExt.Complexity.BooleanFunctions.Hypercontractivity.CoupledTensorizeWitness` |
| `Atlas/StatisticalMechanics/Code/Probability/DecoupledTwoPointClose.lean` | `CSLibExt.Complexity.BooleanFunctions.Hypercontractivity.DecoupledTwoPointRefutation` |
| `Atlas/StatisticalMechanics/Code/Probability/EntropySubadditivity.lean` | `CSLibExt.Complexity.BooleanFunctions.Hypercontractivity.EntropySubadditivity` |
| `Atlas/StatisticalMechanics/Code/Probability/FSClose.lean` | `CSLibExt.Complexity.BooleanFunctions.Hypercontractivity.FourierLogSobolev` |
| `Atlas/StatisticalMechanics/Code/Probability/GlobalLSI.lean` | `CSLibExt.Complexity.BooleanFunctions.Hypercontractivity.GlobalLSI` |
| `Atlas/StatisticalMechanics/Code/Probability/HCTensorLib.lean` | `CSLibExt.Complexity.BooleanFunctions.Hypercontractivity.HCTensorLib` |
| `Atlas/StatisticalMechanics/Code/Probability/LevelInfluenceBound.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.LevelInfluenceBound` |
| `Atlas/StatisticalMechanics/Code/Probability/MasterFamilyProve.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.MasterFamilyImplications` |
| `Atlas/StatisticalMechanics/Code/Probability/MasterFamilyProve2.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.MasterFamilyHighNoise` |
| `Atlas/StatisticalMechanics/Code/Probability/NearHalfBKKKL.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.NearHalfBKKKL` |
| `Atlas/StatisticalMechanics/Code/Probability/PBiasedEntropy.lean` | `CSLibExt.Complexity.BooleanFunctions.Hypercontractivity.PBiasedEntropy` |
| `Atlas/StatisticalMechanics/Code/Probability/PBiasedKKLClose.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.PBiasedKKLImplications` |
| `Atlas/StatisticalMechanics/Code/Probability/PBiasedKKLTruthCheck.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.PBiasedKKLTwoBit` |
| `Atlas/StatisticalMechanics/Code/Probability/PBiasedRhoOptimise.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.PBiasedRhoOptimise` |
| `Atlas/StatisticalMechanics/Code/Probability/RhoOptimiseEngineApply.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.RhoOptimiseEngineApply` |
| `Atlas/StatisticalMechanics/Code/Probability/SharpThresholdWire.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.SharpThresholdWire` |
| `Atlas/StatisticalMechanics/Code/Probability/SummedBKKKLClose.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.SummedBKKKLWitness` |
| `Atlas/StatisticalMechanics/Code/Probability/VarGapClose.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.VarGapImplications` |
| `Atlas/StatisticalMechanics/Code/Probability/VarGapProve.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.VarGapDictator` |
| `Atlas/StatisticalMechanics/Code/Probability/VarGapProve2.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.VarGapAtHalf` |
| `Atlas/StatisticalMechanics/Code/TwoDim/NearHalfKKLWire.lean` | `CSLibExt.Complexity.BooleanFunctions.KKL.NearHalfKKLWire` |

## PhyslibExt (third round)

The third round ported the physics remainder: the random-cluster (FK), Ising, sharpness, Onsager,
Beffara–Duminil-Copin, percolation, OSSS and wall modules that the physics results need. This table
lists 579 of the 635 sources: 577 rows name new modules and 2 name existing modules of the root
libraries that already cover their sources; the ported modules of the other 56 were removed (see
"Ported, then deleted" below). Duplicate and vacuous declarations were removed during the port.
Several ported modules state conditional results or record refutations; their module docs say
exactly what is proved.

| Source file | Module |
| --- | --- |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/ActiveInfluence.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.ActiveInfluence` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/ActiveInfluenceQOne.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.ActiveInfluenceQOne` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/ActiveRussoHamming.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.ActiveRussoHamming` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/AnimalLLN.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.AnimalLLN` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/AnimalLLNas.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.AnimalLLNAlmostSure` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/AnimalLLNsigned.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.AnimalLLNSigned` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/ClusterDomination.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.ClusterDomination` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/ClusterMoments.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.ClusterMoments` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/Duality.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.Duality` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/EulerTorus.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.EulerTorus` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/FiniteMoments.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.FiniteMoments` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/FiniteMomentsFull.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.ClusterSizeMoments` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/Hamming.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.Hamming` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/LongRectangleGeometry.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.LongRectangleGeometry` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/LongRectangleSqrtTrick.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.LongRectangleSqrtTrick` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/LongRectangleTorusCover.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.LongRectangleTorusCover` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/LongRectangleTorusPushforward.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.LongRectangleTorusPushforward` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/LongRectangleTranslationClosure.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.LongRectangleTranslationClosure` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/MaxInfluenceHalf.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.MaxInfluenceHalf` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/MaxInfluencePBiased.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.MaxInfluencePBiased` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/PlanarFKDuality.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.PlanarFKDuality` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/RussoHamming.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.RussoHamming` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/SymmetricThreshold.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.SymmetricThreshold` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/ThresholdLift.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.ThresholdLift` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/TorusCellComplement.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.TorusCellComplement` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/TorusCellCrossing.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.TorusCellCrossing` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/TorusCellDefectClassify.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.TorusCellDefectClassify` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/TorusCellDual.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.TorusCellDual` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/TorusCellFKDuality.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.TorusCellFKDuality` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/TorusCellRN.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.TorusCellRN` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/TorusConnected.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.TorusConnected` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/TorusDefectComplement.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.TorusDefectComplement` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/TorusFKDuality.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.TorusFKDuality` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/TorusGeometricEuler.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.TorusGeometricEuler` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/TorusSquareCrossing.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.TorusSquareCrossing` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/TorusSquareCrossingCounterexample.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.TorusSquareCrossingCounterexample` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/TorusSquareCrossingCover.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.TorusSquareCrossingCover` |
| `Atlas/StatisticalMechanics/Code/BeffaraDC/TorusWindingThinObstruction.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.TorusWindingThinObstruction` |
| `Atlas/StatisticalMechanics/Code/FK/ActiveBoundaryEdges.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ActiveBoundaryEdges` |
| `Atlas/StatisticalMechanics/Code/FK/ActiveBoundaryEquiv.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ActiveBoundaryEquiv` |
| `Atlas/StatisticalMechanics/Code/FK/ActiveEdgeRussoP.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ActiveEdgeRussoP` |
| `Atlas/StatisticalMechanics/Code/FK/ActiveEdges.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ActiveEdges` |
| `Atlas/StatisticalMechanics/Code/FK/BoundaryEdgeAbsorption.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BoundaryEdgeAbsorption` |
| `Atlas/StatisticalMechanics/Code/FK/BoundaryRusso.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BoundaryRusso` |
| `Atlas/StatisticalMechanics/Code/FK/BoundaryScoreLipschitz.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BoundaryScoreLipschitz` |
| `Atlas/StatisticalMechanics/Code/FK/BoxConnectionFullConnection.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BoxConnectionInfiniteConnection` |
| `Atlas/StatisticalMechanics/Code/FK/CircuitLowerBound.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CircuitLowerBound` |
| `Atlas/StatisticalMechanics/Code/FK/ClusterAdaptiveProjection.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ClusterAdaptiveProjection` |
| `Atlas/StatisticalMechanics/Code/FK/ClusterExplorationFreeBoundary.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ClusterExplorationFreeBoundary` |
| `Atlas/StatisticalMechanics/Code/FK/ComparisonQ.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.AntitoneInQ` |
| `Atlas/StatisticalMechanics/Code/FK/ConditionalFibreMass.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ConditionalFibreMass` |
| `Atlas/StatisticalMechanics/Code/FK/ContinuousRectangleCrossing.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ContinuousRectangleCrossing` |
| `Atlas/StatisticalMechanics/Code/FK/DLRUniqueness.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.ErgodicConvexSummands` |
| `Atlas/StatisticalMechanics/Code/FK/DensityDeviationFull.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.OpenCountDeviation` |
| `Atlas/StatisticalMechanics/Code/FK/DlrInfiniteSandwich.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.DlrInfiniteSandwich` |
| `Atlas/StatisticalMechanics/Code/FK/EdgeConfigEventLaw.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.EdgeConfigEventLaw` |
| `Atlas/StatisticalMechanics/Code/FK/EdgeMarginalInfinite.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.EdgeMarginalInfinite` |
| `Atlas/StatisticalMechanics/Code/FK/EdgeSubsetDomainMarkov.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.EdgeSubsetDomainMarkov` |
| `Atlas/StatisticalMechanics/Code/FK/FKGeneralQClusterFKG.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FKGeneralQClusterFKG` |
| `Atlas/StatisticalMechanics/Code/FK/FKGeneralQInfiniteFKG.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FKGeneralQInfiniteFKG` |
| `Atlas/StatisticalMechanics/Code/FK/FKGeneralQTranslation.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FKGeneralQTranslation` |
| `Atlas/StatisticalMechanics/Code/FK/FKLimitsAssembly.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FKQ2InfiniteVolumeLimits` |
| `Atlas/StatisticalMechanics/Code/FK/FKLimitsErgodicUncond.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.WiredLimitErgodicity` |
| `Atlas/StatisticalMechanics/Code/FK/FKQ2Sharp.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FKQ2Sharp` |
| `Atlas/StatisticalMechanics/Code/FK/FinitePatternEnergy.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FinitePatternEnergy` |
| `Atlas/StatisticalMechanics/Code/FK/FreeDLRExtreme.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FreeDLRExtreme` |
| `Atlas/StatisticalMechanics/Code/FK/FreeDLRKernel.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FreeDLRKernel` |
| `Atlas/StatisticalMechanics/Code/FK/FreeNestedDecreasing.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FreeNestedDecreasing` |
| `Atlas/StatisticalMechanics/Code/FK/FreePairMixingFromTail.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FreePairMixingFromTail` |
| `Atlas/StatisticalMechanics/Code/FK/FreeTailErgodicityPrereq.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TailEventWindow` |
| `Atlas/StatisticalMechanics/Code/FK/FreeTailTriviality.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.FreeTailTriviality` |
| `Atlas/StatisticalMechanics/Code/FK/HexagonalOffCentre.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.HexagonalTranslatedBoxes` |
| `Atlas/StatisticalMechanics/Code/FK/HexagonalSharpness.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.HexagonalSharpness` |
| `Atlas/StatisticalMechanics/Code/FK/HexagonalSharpnessOffCentre.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.HexagonalOSSSUniform` |
| `Atlas/StatisticalMechanics/Code/FK/HexagonalSharpnessThreshold.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.HexagonalSharpnessThreshold` |
| `Atlas/StatisticalMechanics/Code/FK/InclusionExclusion.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.InclusionExclusion` |
| `Atlas/StatisticalMechanics/Code/FK/IndexedBoundaryCondition.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.IndexedBoundaryCondition` |
| `Atlas/StatisticalMechanics/Code/FK/IndexedEdgeLumping.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.IndexedEdgeLumping` |
| `Atlas/StatisticalMechanics/Code/FK/InfiniteFiniteEnergy.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.InfiniteFiniteEnergy` |
| `Atlas/StatisticalMechanics/Code/FK/InhomogeneousFKG.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.InhomogeneousFKG` |
| `Atlas/StatisticalMechanics/Code/FK/IvDensityDeviation.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.OpenCountDensityDeviation` |
| `Atlas/StatisticalMechanics/Code/FK/OffCentreConditionalLowerProduct.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.OffCentreConditionalLowerProduct` |
| `Atlas/StatisticalMechanics/Code/FK/OffCentreEventLaw.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.OffCentreEventLaw` |
| `Atlas/StatisticalMechanics/Code/FK/OffCentreFreeDomination.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.OffCentreFreeDomination` |
| `Atlas/StatisticalMechanics/Code/FK/PairMixingGenMixing.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PairMixingGenMixing` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarAspectOrientationNoGo.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.FKGIncreasingComparisonNoGo` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarBurtonKeaneCore.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.BurtonKeaneCore` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarBurtonKeaneMerge.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.BurtonKeaneMerge` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarBurtonKeanePattern.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.BurtonKeanePattern` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarBurtonKeaneTail.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.BurtonKeaneTail` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarBurtonKeaneTrifurcation.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.BurtonKeaneTrifurcation` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarBurtonKeaneUniqueness.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.BurtonKeaneUniqueness` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarCanonicalErgodicity.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.CanonicalErgodicity` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarCanonicalFKG.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.CanonicalFKG` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarCanonicalFiniteEnergy.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.CanonicalFiniteEnergy` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarCanonicalSheffieldFKG.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.CanonicalSheffieldFKG` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarCanonicalTranslation.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.CanonicalTranslation` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarCoherentLimit.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.CoherentLimit` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarCoverage.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Coverage` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarCoverageShells.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.CoverageShells` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarCoverageUpgrade.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.CoverageUpgrade` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarCriticalAssembly.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.CriticalAssembly` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarCriticalReduction.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.CriticalReduction` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarCrossingGluing.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.CrossingGluing` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarDiagonalLimit.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.DiagonalLimit` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarDualBurtonKeane.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.DualBurtonKeane` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarDualPair.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.DualPair` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarDuality.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Duality` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarGraph.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Graph` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarParameterMonotonicity.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.ParameterMonotonicity` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarPercolationApproximation.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.PercolationApproximation` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffield.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.Basic` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldAdaptiveEndpoint.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.CrossNestedEndpoint` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldAdjacentHeight.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.AdjacentHeight` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldApproximatePreference.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.ApproximatePreference` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldArrayClosure.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.ArrayClosure` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldAxisNegation.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.AxisNegation` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldAxisSwap.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.AxisSwap` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldBoundaryBandAssembly.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.BoundaryBandAssembly` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldBoundaryBandPadding.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.BoundaryBandPadding` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldBoundaryEnlargement.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.BoundaryEnlargement` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldBoundaryGrid.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.BoundaryGrid` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldCommonArray.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.CommonArray` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldCommonRectangle.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.CommonRectangle` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldCommonSquareEnlarge.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.CommonSquareEnlarge` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldConnectorReadyCommonSquare.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.ConnectorReadyCommonSquare` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldCrosscut.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.Crosscut` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldCrossingFromArms.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.CrossingFromArms` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldDeepConnector.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.DeepConnector` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldDeepConnectorCage.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.DeepConnectorCage` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldDeepConnectorCageSchedule.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.DeepConnectorCageSchedule` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldDeepConnectorCrosscut.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.DeepConnectorCrosscut` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldDeepConnectorMeasureClosure.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.DeepConnectorMeasureClosure` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldDeepConnectorRows.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.DeepConnectorRows` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldDeepTemplateGridAssembly.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.DeepTemplateGridAssembly` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldDualBoundaryBands.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.DualBoundaryBands` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldDualTranslated.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.DualTranslated` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldDualTransverse.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.DualTransverse` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldExclusion.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.TemplateCrossings` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldGlobalAssembly.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.GlobalAssembly` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldGridAssembly.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.GridAssembly` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlane.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlane` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlaneBarrier.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneBarrier` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlaneCage.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneCage` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlaneCluster.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneCluster` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlaneEscape.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneEscape` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlaneExclusion.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneExclusion` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlaneFiniteStripArms.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneFiniteStripArms` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlaneInfiniteArm.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneInfiniteArm` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlaneInteriorArm.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneInteriorArm` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlaneJoinedArms.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneJoinedArms` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlaneJoinedArmsHighProbability.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneJoinedArmsHighProbability` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlaneMerge.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneMerge` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlaneStrip.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneStrip` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlaneStripUnion.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneStripUnion` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlaneTopologyClosure.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneTopologyClosure` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldHalfPlaneTranslation.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneTranslation` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldLastContact.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.LastContact` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldMacroArrayAssembly.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.MacroArrayAssembly` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldNearBoundary.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.NearBoundary` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldNormalBoundaryBandAssembly.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.NormalBoundaryBandAssembly` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldNormalRotatedSlack.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.NormalRotatedSlack` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldOpenBoundaryCorridor.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.OpenBoundaryCorridor` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldOpenBoundaryCrossover.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.OpenBoundaryCrossover` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldOpenBoundarySource.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.OpenBoundarySource` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldOrientedBoundary.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.OrientedBoundary` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldPairedRecurrence.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.PairedRecurrence` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldPatternSurgery.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.PatternSurgery` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldPreferenceClosure.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.PreferenceClosure` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldPreferenceInterface.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.PreferenceInterface` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldRectangleLimit.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.RectangleLimit` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldRectangleMonotonicity.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.RectangleMonotonicity` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldRectanglePreference.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.RectanglePreference` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldRectangleTranslation.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.RectangleTranslation` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldRecursiveLimits.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.RecursiveLimits` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldRotated.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.Rotated` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldRotatedBoundaryBands.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.RotatedBoundaryBands` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldSourceTransport.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.AdjacentHeightTransport` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldSynchronization.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.ArrayCrossingContradiction` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldTangentialLimitTransport.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.TangentialLimitTransport` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldTemplateGridAssembly.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.TemplateGridAssembly` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldTemplateMerge.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.TemplateMerge` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldTransverseAssembly.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.StripDualBlocking` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldTripleBranchSelection.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.TripleBranchSelection` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldVariablePadding.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.VariablePadding` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarSheffieldWholeArcCrosscut.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.WholeArcCrosscut` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarStrictNoCoexistenceReduction.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.StrictNoCoexistenceReduction` |
| `Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarThermodynamicDuality.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.ThermodynamicDuality` |
| `Atlas/StatisticalMechanics/Code/FK/PlacementClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.LimitTranslationInvariance` |
| `Atlas/StatisticalMechanics/Code/FK/PositiveAssociation.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.PositiveAssociation` |
| `Atlas/StatisticalMechanics/Code/FK/RussoDerivative.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.RussoDerivative` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexCoarseGeometry.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.CoarseGeometry` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexCriticalReduction.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.CriticalReduction` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexDecayTransport.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.DecayTransport` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexFKExternalWeight.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.FKExternalWeight` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexFKFiniteWiredGraphs.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.FKFiniteWiredGraphs` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexFKFiniteWiredSweep.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.FKFiniteWiredSweep` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexFKFiniteWiredWeights.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.FKFiniteWiredWeights` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexFKGlobalSweep.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.FKSimultaneousStarTriangle` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexFKStarTriangle.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.FKStarTriangle` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexFKTorusBoundaryReach.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.FKTorusBoundaryReach` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexFKTorusHomogeneous.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.FKTorusHomogeneous` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexFKTorusSweep.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.FKTorusSweep` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexPairOrbitCharts.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.PairOrbitCharts` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexPeriodicCrossingGeometry.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.PeriodicCrossingGeometry` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexPeriodicDual.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.PeriodicDual` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexPeriodicDualShift.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.PeriodicDualShift` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexPeriodicPlaneEmbedding.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.PeriodicPlaneEmbedding` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexPeriodicStraightIntersection.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.PeriodicStraightIntersection` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexPeriodicVertexGeometry.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.PeriodicVertexGeometry` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexTorusComparison.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.TorusComparison` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexTorusDefectClassify.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.TorusDefectClassify` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexTorusDuality.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.TorusDuality` |
| `Atlas/StatisticalMechanics/Code/FK/TriHexTorusPressureDuality.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.TorusPressureDuality` |
| `Atlas/StatisticalMechanics/Code/FK/TriangularOffCentre.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.TriangularTranslatedBoxes` |
| `Atlas/StatisticalMechanics/Code/FK/TriangularSharpness.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.TriangularSharpness` |
| `Atlas/StatisticalMechanics/Code/FK/TriangularSharpnessOffCentre.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.TriangularOSSSUniform` |
| `Atlas/StatisticalMechanics/Code/FK/TriangularSharpnessThreshold.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.TriangularSharpnessThreshold` |
| `Atlas/StatisticalMechanics/Code/FK/TrifurcationPatternCapstone.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TrifurcationPatternUniqueness` |
| `Atlas/StatisticalMechanics/Code/FK/TwoPointPathLower.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TwoPointPathLower` |
| `Atlas/StatisticalMechanics/Code/FK/WeightedParameterMonotoneClosed.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.WeightedParameterMonotone` |
| `Atlas/StatisticalMechanics/Code/FrontierA/FKCriticalAlgebra.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.CriticalAlgebra` |
| `Atlas/StatisticalMechanics/Code/FrontierA/FKTrihexDuality.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.FKDuality` |
| `Atlas/StatisticalMechanics/Code/FrontierA/FiniteCutHubCount.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.FiniteCutHubCount` |
| `Atlas/StatisticalMechanics/Code/Ising/BackboneExists.lean` | `PhyslibExt.CondensedMatter.IsingModel.BackboneExists` |
| `Atlas/StatisticalMechanics/Code/Ising/DualWalkBoundsClose.lean` | `PhyslibExt.CondensedMatter.IsingModel.KramersWannier.DualWalkLeftRegion` |
| `Atlas/StatisticalMechanics/Code/Ising/HdomNativeWeight.lean` | `PhyslibExt.CondensedMatter.IsingModel.ThreePointSplitMass` |
| `Atlas/StatisticalMechanics/Code/Ising/KWGeometricDual.lean` | `PhyslibExt.CondensedMatter.IsingModel.KramersWannier.GeometricDual` |
| `Atlas/StatisticalMechanics/Code/OSSS/ActiveBoundaryDifferential.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.ActiveBoundaryDifferential` |
| `Atlas/StatisticalMechanics/Code/OSSS/ActiveEdgeDifferential.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.ActiveEdgeDifferential` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptCondBBProof2.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptFiberCross` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptCondReduction.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptCondReduction` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptDisintegration.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptDisintegration` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptMConditional.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptMConditional` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptiveCausalCrossBridge.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveCausalCrossBridge` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptiveCausalCrossMomentClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveCausalCrossFlipMoment` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptiveCausalKernel.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveCausalKernel` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptiveCausalMoments.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveCausalMoments` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptiveCausalOSSS.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveCausalOSSS` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptiveCausalRootFlip.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveCausalRootFlip` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptiveCausalSplice.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveCausalSplice` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptiveCausalWeightedMoments.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveCausalWeightedMoments` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptiveCodingLaw.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveCodingLaw` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptiveCovLowerClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveCovLowerPoincare` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptiveCovLowerGeom.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveCovLowerGeom` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptivePredictableOrder.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptivePredictableOrder` |
| `Atlas/StatisticalMechanics/Code/OSSS/AdaptiveTau.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveTau` |
| `Atlas/StatisticalMechanics/Code/OSSS/CenteredFirstHit.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.CenteredFirstHit` |
| `Atlas/StatisticalMechanics/Code/OSSS/CouplingStructure.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.CouplingStructure` |
| `Atlas/StatisticalMechanics/Code/OSSS/CrossMonotone.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.CrossMonotone` |
| `Atlas/StatisticalMechanics/Code/OSSS/CrossVFKG.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.CrossVFKG` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKQ2SharpUncond.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.FKQ2SharpTheorem` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKRevealmentClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.RevealmentCovLowerBound` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessAssembly.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.Assembly` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessFinal.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.BernoulliPointwiseDifferential` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessUncond.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.SubcriticalCrossingDecay` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeighted.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.Weighted` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeightedCoherentLimit.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedCoherentLimit` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeightedDomain.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedDomain` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeightedDomainActive.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedDomainActive` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeightedHighBeta.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedHighBeta` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeightedInfiniteVolume.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedInfiniteVolume` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeightedIntegration.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedIntegration` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeightedLocalized.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedLocalized` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeightedPeriodic.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedPeriodic` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeightedPeriodicRepair.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedPeriodicRepair` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeightedPhaseClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedPhaseCommonCritical` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeightedPhaseTransport.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedPhaseTransport` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeightedSelectedLaws.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedSelectedLaws` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeightedStrict.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedStrict` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeightedThreshold.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedThreshold` |
| `Atlas/StatisticalMechanics/Code/OSSS/FKSharpnessWeightedWeakLimit.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedWeakLimit` |
| `Atlas/StatisticalMechanics/Code/OSSS/FamilyEqzzzResolution.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveFamilyCovLower` |
| `Atlas/StatisticalMechanics/Code/OSSS/FiniteGraphBoundaryDifferential.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.FiniteGraphBoundaryDifferential` |
| `Atlas/StatisticalMechanics/Code/OSSS/FrontierFamilyClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.FrontierFamilyRevealment` |
| `Atlas/StatisticalMechanics/Code/OSSS/GrandCoupling.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.GrandCoupling` |
| `Atlas/StatisticalMechanics/Code/OSSS/GrandCouplingAssembly.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.GrandCouplingAssembly` |
| `Atlas/StatisticalMechanics/Code/OSSS/HBridgeClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.HorizontalBridgeDecay` |
| `Atlas/StatisticalMechanics/Code/OSSS/Lindeberg.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.Lindeberg` |
| `Atlas/StatisticalMechanics/Code/OSSS/LindebergTree.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.LindebergTree` |
| `Atlas/StatisticalMechanics/Code/OSSS/LocalizedCrossTree.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.LocalizedCrossTree` |
| `Atlas/StatisticalMechanics/Code/OSSS/LogCesaroLimit.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.LogCesaroLimit` |
| `Atlas/StatisticalMechanics/Code/OSSS/MargMonoRand.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.MargMonoRand` |
| `Atlas/StatisticalMechanics/Code/OSSS/MonotoneOSSSAssembly.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.MonotoneOSSSAssembly` |
| `Atlas/StatisticalMechanics/Code/OSSS/MonotonicOSSS.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.MonotonicOSSS` |
| `Atlas/StatisticalMechanics/Code/OSSS/OSFKAssemblyClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.PottsDecay` |
| `Atlas/StatisticalMechanics/Code/OSSS/OptionalStopping.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.OptionalStopping` |
| `Atlas/StatisticalMechanics/Code/OSSS/PerScaleRevealmentClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.PerScaleRevealment` |
| `Atlas/StatisticalMechanics/Code/OSSS/PoincareApp.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.PoincareApp` |
| `Atlas/StatisticalMechanics/Code/OSSS/PredictableTreeQuery.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.PredictableTreeQuery` |
| `Atlas/StatisticalMechanics/Code/OSSS/PrefixCoversClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.PrefixCoversCluster` |
| `Atlas/StatisticalMechanics/Code/OSSS/QueriedCrossTreeClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.QueriedCrossTree` |
| `Atlas/StatisticalMechanics/Code/OSSS/ReachBoxCrossing.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.ReachBoxCrossing` |
| `Atlas/StatisticalMechanics/Code/OSSS/ReachDomination.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.ReachDomination` |
| `Atlas/StatisticalMechanics/Code/OSSS/RevealmentBoundAssembly.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.RevealmentBoundAssembly` |
| `Atlas/StatisticalMechanics/Code/OSSS/RevealmentBoxCrossing.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.RevealmentBoxCrossing` |
| `Atlas/StatisticalMechanics/Code/OSSS/RevealmentTranslation.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.RevealmentTranslation` |
| `Atlas/StatisticalMechanics/Code/OSSS/SharpnessUncond.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.SubcriticalDecayDischarged` |
| `Atlas/StatisticalMechanics/Code/OSSS/SpliceST1.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.TailSelMPSplice` |
| `Atlas/StatisticalMechanics/Code/OSSS/StepCov.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.StepCov` |
| `Atlas/StatisticalMechanics/Code/OSSS/TailCondLaw.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.TailCondLaw` |
| `Atlas/StatisticalMechanics/Code/OSSS/TailCondLawClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.TailCondLawConstant` |
| `Atlas/StatisticalMechanics/Code/OSSS/TailSelMP.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.TailSelMP` |
| `Atlas/StatisticalMechanics/Code/OSSS/TailSelMPClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.TailSelMPRecovery` |
| `Atlas/StatisticalMechanics/Code/OSSS/UBlockFactor.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.UBlockFactor` |
| `Atlas/StatisticalMechanics/Code/OSSS/UFactorHelper.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.FactorOneComponent` |
| `Atlas/StatisticalMechanics/Code/OSSS/WiredBoxDifferential.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WiredBoxDifferential` |
| `Atlas/StatisticalMechanics/Code/OSSS/WiredBoxLocalized.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WiredBoxLocalized` |
| `Atlas/StatisticalMechanics/Code/OSSS/WiredBoxOffCentre.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WiredBoxOffCentre` |
| `Atlas/StatisticalMechanics/Code/Percolation/ArmEndDisjointClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmEndDisjoint` |
| `Atlas/StatisticalMechanics/Code/Percolation/ArmReachComponentClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmReachComponent` |
| `Atlas/StatisticalMechanics/Code/Percolation/AvoidingAttachment.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.AvoidingAttachment` |
| `Atlas/StatisticalMechanics/Code/Percolation/AvoidingRoutingResidue.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.OriginAvoidingResidues` |
| `Atlas/StatisticalMechanics/Code/Percolation/AxisAssignmentClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.AxisAssignment` |
| `Atlas/StatisticalMechanics/Code/Percolation/BKArmSelectorClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RootedTreeArmSelection` |
| `Atlas/StatisticalMechanics/Code/Percolation/BKForestLib.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ForestPeel` |
| `Atlas/StatisticalMechanics/Code/Percolation/BKHallSDRClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.HallArmEnds` |
| `Atlas/StatisticalMechanics/Code/Percolation/BKSpanningTreeClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BoxOpenForest` |
| `Atlas/StatisticalMechanics/Code/Percolation/BoundaryPruningClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BoundaryPruning` |
| `Atlas/StatisticalMechanics/Code/Percolation/BoxMengerAttachment.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BoxMengerAttachment` |
| `Atlas/StatisticalMechanics/Code/Percolation/BoxMergeFreeMenger.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BoxMergeFreeMenger` |
| `Atlas/StatisticalMechanics/Code/Percolation/BurtonKeaneAttachment.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BurtonKeaneAttachment` |
| `Atlas/StatisticalMechanics/Code/Percolation/BurtonKeaneClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BernoulliErgodicFiniteEnergy` |
| `Atlas/StatisticalMechanics/Code/Percolation/BurtonKeaneClose2.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmEndsDistinct` |
| `Atlas/StatisticalMechanics/Code/Percolation/BurtonKeaneMergeGeom.lean` | `MathlibExt.Probability.Percolation.BurtonKeane.FiniteModification` |
| `Atlas/StatisticalMechanics/Code/Percolation/CanonBurtonKeane.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CanonBurtonKeane` |
| `Atlas/StatisticalMechanics/Code/Percolation/CanonForestCount.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CanonForestCount` |
| `Atlas/StatisticalMechanics/Code/Percolation/CanonTrifProb.lean` | `MathlibExt.Probability.Percolation.BurtonKeane.EncounterCount` |
| `Atlas/StatisticalMechanics/Code/Percolation/CanonicalCountFinal.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CanonicalTrifCountBound` |
| `Atlas/StatisticalMechanics/Code/Percolation/CanonicalTrifCount.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CanonicalTrifCount` |
| `Atlas/StatisticalMechanics/Code/Percolation/ClusterAttachment.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClusterAttachment` |
| `Atlas/StatisticalMechanics/Code/Percolation/ClusterMeetsCorridorProof.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClusterMeetsCorridor` |
| `Atlas/StatisticalMechanics/Code/Percolation/ClusterReachesRay.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClusterReachesRay` |
| `Atlas/StatisticalMechanics/Code/Percolation/ClusterRunsAxisFE.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClusterRunsAxisFE` |
| `Atlas/StatisticalMechanics/Code/Percolation/CorridorConfinement.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CorridorConfinement` |
| `Atlas/StatisticalMechanics/Code/Percolation/CorridorConnectProof.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CorridorConnect` |
| `Atlas/StatisticalMechanics/Code/Percolation/CorridorSidesFromClusters.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CorridorSidesFromClusters` |
| `Atlas/StatisticalMechanics/Code/Percolation/DecoupledForestCount.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.DecoupledForestCount` |
| `Atlas/StatisticalMechanics/Code/Percolation/DisjointArmEndsClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ForestLeafInjectionBound` |
| `Atlas/StatisticalMechanics/Code/Percolation/DisjointArmEndsFinal.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.PrivateArmTwoTrif` |
| `Atlas/StatisticalMechanics/Code/Percolation/DisjointArmEndsProve.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GlobalCutSeparation` |
| `Atlas/StatisticalMechanics/Code/Percolation/DisjointArmEndsProve2.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.SingleCutSeparation` |
| `Atlas/StatisticalMechanics/Code/Percolation/FacPairwiseClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.DirectionalDivergence` |
| `Atlas/StatisticalMechanics/Code/Percolation/ForestAcyclicityClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.PairwiseCutSeparation` |
| `Atlas/StatisticalMechanics/Code/Percolation/ForestColouringClose2.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RootedSingleCutSeparation` |
| `Atlas/StatisticalMechanics/Code/Percolation/ForestLeafCountClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.SpanningTreeLeafCount` |
| `Atlas/StatisticalMechanics/Code/Percolation/ForestLeafDisjointClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.OutwardArm` |
| `Atlas/StatisticalMechanics/Code/Percolation/ForestLeafInjection.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ForestLeafInjection` |
| `Atlas/StatisticalMechanics/Code/Percolation/ForestPathStructure.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ForestPathStructure` |
| `Atlas/StatisticalMechanics/Code/Percolation/ForestRootingClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.TwoSidedPrivateFar` |
| `Atlas/StatisticalMechanics/Code/Percolation/ForestSelectorProve.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.DivergentArmOrder` |
| `Atlas/StatisticalMechanics/Code/Percolation/GeneralTrifurcationPattern.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GeneralTrifurcationPattern` |
| `Atlas/StatisticalMechanics/Code/Percolation/GridBoxConnected.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GridBoxConnected` |
| `Atlas/StatisticalMechanics/Code/Percolation/HrouteDisjointPaths.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CorridorCoverRouting` |
| `Atlas/StatisticalMechanics/Code/Percolation/HrouteHighDim.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.HighDimRouting` |
| `Atlas/StatisticalMechanics/Code/Percolation/InfiniteClusterTail.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.InfiniteClusterTail` |
| `Atlas/StatisticalMechanics/Code/Percolation/LatticeMengerAttach.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.LatticeMengerAttach` |
| `Atlas/StatisticalMechanics/Code/Percolation/LatticeMengerClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.LatticeMengerAttachData` |
| `Atlas/StatisticalMechanics/Code/Percolation/LatticeThreeExitTree.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.LatticeThreeExitTree` |
| `Atlas/StatisticalMechanics/Code/Percolation/LeafHallClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BoundaryArmInjection` |
| `Atlas/StatisticalMechanics/Code/Percolation/MengerCorridors.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.MengerCorridors` |
| `Atlas/StatisticalMechanics/Code/Percolation/MengerRouting.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.MengerRouting` |
| `Atlas/StatisticalMechanics/Code/Percolation/OpenSpanningForestClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.PeeledBoxForest` |
| `Atlas/StatisticalMechanics/Code/Percolation/OutwardArmForestClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.OutwardArmForest` |
| `Atlas/StatisticalMechanics/Code/Percolation/PrivateArmProve.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoherentArmSelector` |
| `Atlas/StatisticalMechanics/Code/Percolation/RootedForestPeelClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoverArmDivergence` |
| `Atlas/StatisticalMechanics/Code/Percolation/RootedTreeSelectorClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RootedColoredForest` |
| `Atlas/StatisticalMechanics/Code/Percolation/RunsAlongAxisProof.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RunsAlongAxis` |
| `Atlas/StatisticalMechanics/Code/Percolation/SecondPeelingClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.SpanForestArms` |
| `Atlas/StatisticalMechanics/Code/Percolation/SingleLeafHallClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.TreeForestData` |
| `Atlas/StatisticalMechanics/Code/Percolation/SpanForestArmsClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmForestReaching` |
| `Atlas/StatisticalMechanics/Code/Percolation/SpanningTreeArmClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClawDivergentArmOrder` |
| `Atlas/StatisticalMechanics/Code/Percolation/SpanningTreeRealiseClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ForestLeafSelection` |
| `Atlas/StatisticalMechanics/Code/Percolation/SpanningTreeTrifClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RootedSpanningForest` |
| `Atlas/StatisticalMechanics/Code/Percolation/ThreeArmCoverClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ThreeArmCover` |
| `Atlas/StatisticalMechanics/Code/Percolation/ThreePendantTree.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ThreePendantTree` |
| `Atlas/StatisticalMechanics/Code/Percolation/TrifurcationConstruct.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.MergeFreeTrifurcation` |
| `Atlas/StatisticalMechanics/Code/Percolation/TrifurcationConstruction.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.TrifurcationConstruction` |
| `Atlas/StatisticalMechanics/Code/Percolation/TrifurcationCount.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.TrifurcationCount` |
| `Atlas/StatisticalMechanics/Code/Percolation/TrifurcationExistence.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.TrifurcationExistence` |
| `Atlas/StatisticalMechanics/Code/Percolation/TrifurcationExistence2.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClusterAttachData` |
| `Atlas/StatisticalMechanics/Code/Percolation/TrifurcationFiniteEnergy.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.TrifurcationFiniteEnergy` |
| `Atlas/StatisticalMechanics/Code/Percolation/TrifurcationPatternMeasure.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.TrifurcationPatternMeasure` |
| `Atlas/StatisticalMechanics/Code/Percolation/TwoFoldForestArmsClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.LeafDisjointSelection` |
| `Atlas/StatisticalMechanics/Code/Percolation/TwoFoldHallClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.TwoFoldForestArms` |
| `Atlas/StatisticalMechanics/Code/Probability/MeasurableFKGClosure.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.MeasurableFKGClosure` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABBoundaryLimit.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABBoundaryLimit` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABBoundaryPhi.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABBoundaryPhi` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABBoundaryProfile.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABBoundaryProfile` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABBoundarySquareRoot.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABBoundarySquareRoot` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABForwardCharacteristic.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABForwardCharacteristic` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABMeanfieldGhost.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABMeanfieldGhost` |
| `Atlas/StatisticalMechanics/Code/Sharpness/ABMeanfieldLimit.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABMeanfieldLimit` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BKFirstExit.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.SusceptibilityFirstExit` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneActualSelectorObstruction.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.ActualSelectorObstruction` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneActualSelectorSwitching.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.ActualSelectorSwitching` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneAsymmetricCoordinateCertificate.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.AsymmetricCoordinateCertificate` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneBondwiseOrderedExploration.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.BondwiseOrderedExploration` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneConcreteBondProgram.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.ConcreteBondProgram` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneConcreteSelector.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.ConcreteSelector` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneConcreteSelectorObstruction.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.ConcreteSelectorObstruction` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneExplorationCutAdmissible.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.ExplorationCutAdmissible` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneExplorationRealization.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.ExplorationRealization` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneExplorationSelector.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.ExplorationSelector` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneExplorationSelectorAdmissible.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.ExplorationSelectorAdmissible` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneMultiStepBondProgram.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.MultiStepBondProgram` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneOrderedDeterminedCut.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.OrderedDeterminedCut` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneOrderedDeterminedCutObstruction.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.OrderedDeterminedCutObstruction` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneP2CoordinateReindex.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.P2CoordinateReindex` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneP2CoordinateToggleObstruction.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.P2CoordinateToggleObstruction` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneP2CutResummation.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.P2CutResummation` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneP2Quantitative.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.P2Quantitative` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneP3Domain.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.P3Domain` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackbonePartialEdgeCopyObstruction.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.SupportLexDomainResummationCounterexample` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackbonePartialEdgeCopySwitching.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.PartialEdgeCopySwitching` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackbonePartialP2Reindex.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.PartialP2Reindex` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneSelectorCompatible.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.SupportLexSelector` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneSupportLexCounterexample.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.SupportLexCounterexample` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneSupportLexK4Literal.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.SupportLexK4Literal` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneSupportLexK4Realization.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.SupportLexK4Realization` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneSupportLexParityBridge.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.SupportLexParityBridge` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneTwoEdgeBondProgram.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.TwoEdgeBondProgram` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneTwoEdgeBondToggle.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.TwoEdgeBondToggle` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneTwoEdgeCycleObstruction.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.TwoEdgeCycleObstruction` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneTwoEdgeCyclePairToggle.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.TwoEdgeCyclePairToggle` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BackboneTwoEdgeExhaustiveProgram.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.TwoEdgeExhaustiveProgram` |
| `Atlas/StatisticalMechanics/Code/Sharpness/BetaFormPerco.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.BetaFormPerco` |
| `Atlas/StatisticalMechanics/Code/Sharpness/FiniteRangePerco.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.FiniteRangePerco` |
| `Atlas/StatisticalMechanics/Code/Sharpness/Item1Htc1.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.TildePcBetaForm` |
| `Atlas/StatisticalMechanics/Code/Sharpness/Item3PercoLattice.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.PercoSubcriticalDecay` |
| `Atlas/StatisticalMechanics/Code/Sharpness/MeanfieldTargetReassembly.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.MeanfieldTargetReassembly` |
| `Atlas/StatisticalMechanics/Code/Sharpness/NontrivialAssembly.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.SharpnessBetaFormDimTwo` |
| `Atlas/StatisticalMechanics/Code/Sharpness/PercoSusceptibility.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.PercoSusceptibility` |
| `Atlas/StatisticalMechanics/Code/Sharpness/PivotalFactorComplete.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.PivotalSurfaceFactor` |
| `Atlas/StatisticalMechanics/Code/Sharpness/SharpnessAssembly.lean` | `PhyslibExt.CondensedMatter.IsingModel.Sharpness.SharpnessAssembly` |
| `Atlas/StatisticalMechanics/Code/TwoDim/ZhangBKData.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.ZhangBKData` |
| `Atlas/StatisticalMechanics/Code/TwoDim/ZhangFaithfulExclusive.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.ZhangFaithfulExclusive` |
| `Atlas/StatisticalMechanics/Code/TwoDim/ZhangFixedK.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.ZhangFixedK` |
| `Atlas/StatisticalMechanics/Code/TwoDim/ZhangHarris.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.ZhangHarris` |
| `Atlas/StatisticalMechanics/Code/Universality/BXPMinimalHyp.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.BXPMinimalHyp` |
| `Atlas/StatisticalMechanics/Code/Universality/ConnectedRCoastClose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.LeftFillInteriorArc` |
| `Atlas/StatisticalMechanics/Code/Universality/KestenBXPWire.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.KestenBXP` |
| `Atlas/StatisticalMechanics/Code/Universality/RSWLowestCrossing.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.RSWLowestCrossing` |
| `Atlas/StatisticalMechanics/Code/Walls/bc101mengergap.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.MengerGapThreeArms` |
| `Atlas/StatisticalMechanics/Code/Walls/bc102armleafboundary.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmLeafBoundary` |
| `Atlas/StatisticalMechanics/Code/Walls/bc103contractdeg.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ContractedGraphDegree` |
| `Atlas/StatisticalMechanics/Code/Walls/bc105contraction.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.TrifOverlapContraction` |
| `Atlas/StatisticalMechanics/Code/Walls/bc106separated.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.SeparatedTrifContraction` |
| `Atlas/StatisticalMechanics/Code/Walls/bc107harmbox.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.HarmBoxCoarseReach` |
| `Atlas/StatisticalMechanics/Code/Walls/bc108sublatticeforest.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.SublatticeForest` |
| `Atlas/StatisticalMechanics/Code/Walls/bc110globalforest.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GlobalForestContraction` |
| `Atlas/StatisticalMechanics/Code/Walls/bc112sepcontract.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.SeparatedHubContraction` |
| `Atlas/StatisticalMechanics/Code/Walls/bc113boundaryforest.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BoundaryForestDegree` |
| `Atlas/StatisticalMechanics/Code/Walls/bc114haschild.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.InternalArmChild` |
| `Atlas/StatisticalMechanics/Code/Walls/bc116armproof.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmThroughPathCover` |
| `Atlas/StatisticalMechanics/Code/Walls/bc118pathmember.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.PendantPathMember` |
| `Atlas/StatisticalMechanics/Code/Walls/bc121trifcount.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.AnchoredLeafTrifCount` |
| `Atlas/StatisticalMechanics/Code/Walls/bc12core.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.OriginTrifurcationRewiring` |
| `Atlas/StatisticalMechanics/Code/Walls/bc16menger.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.MengerSeparatorPath` |
| `Atlas/StatisticalMechanics/Code/Walls/bc17menger.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.MengerEdgeRestriction` |
| `Atlas/StatisticalMechanics/Code/Walls/bc18mengerhard.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.MengerRestrictedReach` |
| `Atlas/StatisticalMechanics/Code/Walls/bc19menger.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.MengerFanPaths` |
| `Atlas/StatisticalMechanics/Code/Walls/bc20mengerroute.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.MengerOriginRoute` |
| `Atlas/StatisticalMechanics/Code/Walls/bc21trifurc.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.MengerTrifurcation` |
| `Atlas/StatisticalMechanics/Code/Walls/bc24coarsetrif.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseTrifArms` |
| `Atlas/StatisticalMechanics/Code/Walls/bc25renormcount.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RenormalizedForestCount` |
| `Atlas/StatisticalMechanics/Code/Walls/bc26forest.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.PrivateFarForest` |
| `Atlas/StatisticalMechanics/Code/Walls/bc27forestroot.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.PrivateFarArmOrder` |
| `Atlas/StatisticalMechanics/Code/Walls/bc28forestroot.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmDivergenceRank` |
| `Atlas/StatisticalMechanics/Code/Walls/bc29armdiv.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RootedArmDivergence` |
| `Atlas/StatisticalMechanics/Code/Walls/bc2_core.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ForcedCorridorRouting` |
| `Atlas/StatisticalMechanics/Code/Walls/bc2_cutunbounded.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CorridorCutUnbounded` |
| `Atlas/StatisticalMechanics/Code/Walls/bc2_forcedpathconn.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ForcedPathChain` |
| `Atlas/StatisticalMechanics/Code/Walls/bc2_forcemono.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ForceMonotone` |
| `Atlas/StatisticalMechanics/Code/Walls/bc2_raydisjoint.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CorridorRayDisjoint` |
| `Atlas/StatisticalMechanics/Code/Walls/bc2_threewitnesses.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ThreeDisjointWitnesses` |
| `Atlas/StatisticalMechanics/Code/Walls/bc30armforest.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.DownArmForest` |
| `Atlas/StatisticalMechanics/Code/Walls/bc31globalarm.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GlobalDownArm` |
| `Atlas/StatisticalMechanics/Code/Walls/bc32forestsep.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.EscapingArmForest` |
| `Atlas/StatisticalMechanics/Code/Walls/bc33escaping.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.AvoidingRayEscape` |
| `Atlas/StatisticalMechanics/Code/Walls/bc34ray.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.AvoidingRayReach` |
| `Atlas/StatisticalMechanics/Code/Walls/bc35globalarm.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CutAvoidingRayArm` |
| `Atlas/StatisticalMechanics/Code/Walls/bc36rooteddiv.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RootedSelfDivergence` |
| `Atlas/StatisticalMechanics/Code/Walls/bc37armadj.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmForestRooting` |
| `Atlas/StatisticalMechanics/Code/Walls/bc38acyclic.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmCutAcyclic` |
| `Atlas/StatisticalMechanics/Code/Walls/bc39spanning.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmCutSpanning` |
| `Atlas/StatisticalMechanics/Code/Walls/bc3_anchordecomp.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CorridorAnchorDecomposition` |
| `Atlas/StatisticalMechanics/Code/Walls/bc3_barrierblocks.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClosedBarrierBlocks` |
| `Atlas/StatisticalMechanics/Code/Walls/bc3_core.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CorridorDisjointClusters` |
| `Atlas/StatisticalMechanics/Code/Walls/bc3_distinctwitnessclusters.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.OriginCutDistinctWitnesses` |
| `Atlas/StatisticalMechanics/Code/Walls/bc3_rhoedgecases.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RhoEdgeCases` |
| `Atlas/StatisticalMechanics/Code/Walls/bc40funnel.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmCutFunnel` |
| `Atlas/StatisticalMechanics/Code/Walls/bc41rootside.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmRootSide` |
| `Atlas/StatisticalMechanics/Code/Walls/bc42rootward.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RootwardAvoidingWalk` |
| `Atlas/StatisticalMechanics/Code/Walls/bc43rootparent.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RootParentWard` |
| `Atlas/StatisticalMechanics/Code/Walls/bc44rootwalk.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.FarRankRootWalk` |
| `Atlas/StatisticalMechanics/Code/Walls/bc45depthwalk.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RootDepthWalk` |
| `Atlas/StatisticalMechanics/Code/Walls/bc46funnelproof.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmFunnelParent` |
| `Atlas/StatisticalMechanics/Code/Walls/bc47trifarms.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClassicalTrifArms` |
| `Atlas/StatisticalMechanics/Code/Walls/bc48classical.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClassicalTrifCount` |
| `Atlas/StatisticalMechanics/Code/Walls/bc49finiteenergy.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClassicalPrecursorFiniteEnergy` |
| `Atlas/StatisticalMechanics/Code/Walls/bc4_avoidingsurvives.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.OriginCutAvoidingSurvives` |
| `Atlas/StatisticalMechanics/Code/Walls/bc4_core.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.OriginCutNeighbour` |
| `Atlas/StatisticalMechanics/Code/Walls/bc4_nbrfinite.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.OriginNeighbourFinite` |
| `Atlas/StatisticalMechanics/Code/Walls/bc4_pigeonhole.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.InfiniteUnionPigeonhole` |
| `Atlas/StatisticalMechanics/Code/Walls/bc50arminjection.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmInjectionCount` |
| `Atlas/StatisticalMechanics/Code/Walls/bc51armforest.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GlobalArmForest` |
| `Atlas/StatisticalMechanics/Code/Walls/bc52jordanbridge.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.AcyclicForestJordanBridge` |
| `Atlas/StatisticalMechanics/Code/Walls/bc53harmbox.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CanonicalHarmBox` |
| `Atlas/StatisticalMechanics/Code/Walls/bc54coarse.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseBoundaryTrifCount` |
| `Atlas/StatisticalMechanics/Code/Walls/bc55route.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BoxMengerRoute` |
| `Atlas/StatisticalMechanics/Code/Walls/bc56menger.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.AxisNeighbourMenger` |
| `Atlas/StatisticalMechanics/Code/Walls/bc57coarsetrif.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseTrifNeighbourReach` |
| `Atlas/StatisticalMechanics/Code/Walls/bc58wholebox.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.WholeBoxOpenTrif` |
| `Atlas/StatisticalMechanics/Code/Walls/bc59corridors.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.OriginCorridors` |
| `Atlas/StatisticalMechanics/Code/Walls/bc60upperlines.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.UpperLinesReach` |
| `Atlas/StatisticalMechanics/Code/Walls/bc61coarsebox.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseBoxUpperLines` |
| `Atlas/StatisticalMechanics/Code/Walls/bc62coarseclose.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseTrifRemoveSites` |
| `Atlas/StatisticalMechanics/Code/Walls/bc63coarseforest.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseArmForestCount` |
| `Atlas/StatisticalMechanics/Code/Walls/bc64coarseembed.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseStarForestEmbedding` |
| `Atlas/StatisticalMechanics/Code/Walls/bc65connected.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseForestConnected` |
| `Atlas/StatisticalMechanics/Code/Walls/bc66assembly.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseBoundaryForest` |
| `Atlas/StatisticalMechanics/Code/Walls/bc67supervertex.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.TrifSuperVertex` |
| `Atlas/StatisticalMechanics/Code/Walls/bc68Gnforest.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GnBoundaryForest` |
| `Atlas/StatisticalMechanics/Code/Walls/bc69count.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GlobalForestLeafCount` |
| `Atlas/StatisticalMechanics/Code/Walls/bc6raysetdef.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.OffBoxRaySet` |
| `Atlas/StatisticalMechanics/Code/Walls/bc70globalforest.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GlobalStarForest` |
| `Atlas/StatisticalMechanics/Code/Walls/bc71spanningtree.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ForestNeighbourSpanningTree` |
| `Atlas/StatisticalMechanics/Code/Walls/bc72quotient.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BoxQuotient` |
| `Atlas/StatisticalMechanics/Code/Walls/bc73sublattice.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.SublatticeDisjointBoxes` |
| `Atlas/StatisticalMechanics/Code/Walls/bc74disjointforest.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.SublatticeDisjointForest` |
| `Atlas/StatisticalMechanics/Code/Walls/bc75spanningtree.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.FiberForestSpanningTree` |
| `Atlas/StatisticalMechanics/Code/Walls/bc76buffer.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BoxBuffer` |
| `Atlas/StatisticalMechanics/Code/Walls/bc77expectation.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.TopNullExpectation` |
| `Atlas/StatisticalMechanics/Code/Walls/bc78mergedichotomy.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseMergeDichotomy` |
| `Atlas/StatisticalMechanics/Code/Walls/bc79finiteN.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.TopNullFiniteVolume` |
| `Atlas/StatisticalMechanics/Code/Walls/bc7distinctwitnessclusters.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CutDistinctWitnessClusters` |
| `Atlas/StatisticalMechanics/Code/Walls/bc7nocrossing.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CutClusterNoCrossing` |
| `Atlas/StatisticalMechanics/Code/Walls/bc80gntrifcount.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GnBranchLeafCount` |
| `Atlas/StatisticalMechanics/Code/Walls/bc81gncutae.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GnCoarseInfiniteCluster` |
| `Atlas/StatisticalMechanics/Code/Walls/bc82singleboxcount.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.SingleBoxCount` |
| `Atlas/StatisticalMechanics/Code/Walls/bc83genuinetrif.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GenuineTrifUpperLines` |
| `Atlas/StatisticalMechanics/Code/Walls/bc84leafboundary.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.FiberLeafBoundary` |
| `Atlas/StatisticalMechanics/Code/Walls/bc85bootstrap.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CountBootstrap` |
| `Atlas/StatisticalMechanics/Code/Walls/bc86finiteNcount.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.FiniteVolumeCutCount` |
| `Atlas/StatisticalMechanics/Code/Walls/bc87prune.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.OutsideLeafPrune` |
| `Atlas/StatisticalMechanics/Code/Walls/bc88genuinecount.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GenuineRayCount` |
| `Atlas/StatisticalMechanics/Code/Walls/bc89genuinetrifae.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GenuineTrifAlmostSure` |
| `Atlas/StatisticalMechanics/Code/Walls/bc8core.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CanonicalOriginRewiring` |
| `Atlas/StatisticalMechanics/Code/Walls/bc8cutleavesinfinite.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CutLeavesInfinite` |
| `Atlas/StatisticalMechanics/Code/Walls/bc8distinctcutclusters.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.DistinctCutClusters` |
| `Atlas/StatisticalMechanics/Code/Walls/bc8nocrossing.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.DisjointCutNoCrossing` |
| `Atlas/StatisticalMechanics/Code/Walls/bc8removeforcecomm.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RemoveForceCommute` |
| `Atlas/StatisticalMechanics/Code/Walls/bc90boxopenforest.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GenuineBoxOpenForest` |
| `Atlas/StatisticalMechanics/Code/Walls/bc93badbox.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BadBox` |
| `Atlas/StatisticalMechanics/Code/Walls/bc94density.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GenuineTrifDensity` |
| `Atlas/StatisticalMechanics/Code/Walls/bc95forestdensity.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ForestArmDensity` |
| `Atlas/StatisticalMechanics/Code/Walls/bc96singlesiterewiring.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.SingleSiteRewiring` |
| `Atlas/StatisticalMechanics/Code/Walls/bc97precursor.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GenuinePrecursor` |
| `Atlas/StatisticalMechanics/Code/Walls/bc98mcoroute.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BoxAttachPrecursor` |
| `Atlas/StatisticalMechanics/Code/Walls/bc99connect.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.NeighbourBoxConnect` |
| `Atlas/StatisticalMechanics/Code/Walls/bc9core.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.OriginBoxRewiring` |
| `Atlas/StatisticalMechanics/Code/Walls/bc9cutsurvives.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CutClusterSurvives` |
| `Atlas/StatisticalMechanics/Code/Walls/bc9distinctcutclusters.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ThreeDistinctCutClusters` |
| `Atlas/StatisticalMechanics/Code/Walls/bc9nbrcutcluster.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.NeighbourCutCluster` |
| `Atlas/StatisticalMechanics/Code/Walls/bc_cutunbounded.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CutUnboundedCoordinate` |
| `Atlas/StatisticalMechanics/Code/Walls/bc_mouthcorridor.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CorridorMouth` |
| `Atlas/StatisticalMechanics/Code/Walls/bc_wiringforcesopen.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.WiringForcesOpen` |
| `Atlas/StatisticalMechanics/Code/Walls/bcorcorridors.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ReflectedCorridors` |
| `Atlas/StatisticalMechanics/Code/Walls/bfc2indep.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.MeasurableDependence` |
| `Atlas/StatisticalMechanics/Code/Walls/bkm_dccstepopen.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CorridorStepOpen` |
| `Atlas/StatisticalMechanics/Code/Walls/bkm_dccthreeaxes.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CorridorThreeAxes` |
| `Atlas/StatisticalMechanics/Code/Walls/bkm_dccwitnessnezero.lean` | `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CorridorWitnessRemoveSite` |
| `Atlas/StatisticalMechanics/Code/Walls/ceosimplecycle.lean` | `PhyslibExt.CondensedMatter.IsingModel.KramersWannier.ShiftSquareCycle` |
| `Atlas/StatisticalMechanics/Code/Walls/dowdartwinding.lean` | `PhyslibExt.CondensedMatter.IsingModel.KramersWannier.CrossEdgeMatchingForms` |
| `Atlas/StatisticalMechanics/Code/Walls/fwrfaceregion.lean` | `PhyslibExt.CondensedMatter.IsingModel.KramersWannier.FaceRegion` |
| `Atlas/StatisticalMechanics/Code/Walls/jbwbridge.lean` | `PhyslibExt.CondensedMatter.IsingModel.KramersWannier.BridgeGap` |
| `Atlas/StatisticalMechanics/Code/Walls/kwceventtocut.lean` | `PhyslibExt.CondensedMatter.IsingModel.KramersWannier.DualWalkToPrimalWalk` |
| `Atlas/StatisticalMechanics/Code/Walls/rpccrossflip.lean` | `PhyslibExt.CondensedMatter.IsingModel.KramersWannier.RayCrossFlip` |

## Not ported

Like every source, the files below are kept only in the [archive](#archive). Counts are
modules (`.lean` files) and lines (`wc -l`) after the third round. Each module is counted once,
under the first category that applies in the order below. All 6,970 `.lean` files under `Code/` are
accounted for: 655 first-round rows (654 map to a module; the
`Code/Percolation/ClusterDualContour.lean` row records its removal), 235 second-round rows (199
MathlibExt and 36 CSLibExt), 579 third-round rows (577 map to a new module and 2 to an existing
one), 4 second-round and 56 third-round ported-then-deleted modules, and 5,442 modules in the
categories below. `Code/Percolation/ClusterDualContour.lean` occurs in both the first- and
second-round tables (removed in the first round, its definition ported in the second):
655 + 235 + 579 - 1 + 4 + 56 + 5,442 = 6,970. The root import file
`Atlas/StatisticalMechanics/Code.lean` is not a counted source.

### Excluded from the physics port (1 module, 293 lines)

- `Atlas/StatisticalMechanics/Code/Onsager/WindingInvestigate.lean`. It is a root module (nothing
  imports it) that assumes the refuted `BalancePreservingContraction` /
  `bpc_BalanceSaturatingContraction` and uses `bpc_totalTurn_eq_four_value_of_saturating`, a vacuous
  declaration deleted in an earlier round. Porting it would bring back vacuous statements.

### `Check*` verification files (1,981 modules, 39,452 lines)

These are scratch files (`Check*.lean`) that state or `#check` a result to confirm that it
elaborates. They hold no reusable mathematics, and no ported module imports them.

### Frontier and exploratory directories (2,087 modules, 1,025,815 lines)

These are exploratory attempts on open or out-of-scope problems. No ported module imports them. The
counts exclude `Check*` files and the 3 `FrontierA` modules ported in the third round. The `Exact3D`
row includes the root file `Code/Exact3D.lean`.

| Directory | Modules | Lines |
| --- | ---: | ---: |
| `FrontierA` | 1124 | 388,661 |
| `FrontierB` | 114 | 37,779 |
| `FrontierC` | 1 | 490 |
| `FrontierD` | 738 | 256,394 |
| `Exact3D` | 110 | 342,491 |

### Unused scaffolding (1,034 modules, 507,152 lines)

These are intermediate steps and alternative routes that no ported module imports.

| Directory | Modules | Lines |
| --- | ---: | ---: |
| `Universality` | 425 | 303,540 |
| `Walls` | 609 | 203,612 |

### Unused modules in the physics areas (339 modules, 129,039 lines)

These modules sit in physics directories but are imported by no ported module. They are used only by `Check*` files, frontier files or each other, or by nothing
at all: superseded routes, conditional "close" files, and obstruction notes.

| Directory | Modules | Lines |
| --- | ---: | ---: |
| `BeffaraDC` | 4 | 2,131 |
| `FK` | 63 | 25,212 |
| `Ising` | 187 | 72,329 |
| `IsingFK` | 3 | 514 |
| `Lattice` | 2 | 976 |
| `OSSS` | 9 | 4,948 |
| `Onsager` | 59 | 19,540 |
| `RSW` | 3 | 973 |
| `SLE` | 5 | 1,115 |
| `Sharpness` | 4 | 1,301 |

### Ported, then deleted

- `Atlas/StatisticalMechanics/Code/Foundations/Kolmogorov.lean` (second round). Every declaration
  in its ported copy was a wrapper around Mathlib's `MeasureTheory.Measure.infinitePi` API with no
  users, so the declarations were deleted and the empty module was removed. Use Mathlib's
  `Measure.infinitePi` instead.
- Third round: 2 of the 635 sources are covered by existing modules of the root libraries, and the
  ported modules of 56 sources were removed; each of the other 577 has its own module.
  Sources covered by existing modules of the root libraries (their rows above name these modules):
  - `Code/Percolation/BurtonKeaneMergeGeom.lean` →
    `MathlibExt.Probability.Percolation.BurtonKeane.FiniteModification`, whose module doc names this
    source. Its ported module
    `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BurtonKeaneMergeGeom` was removed:
    `StatMech.Percolation.hmergeGeom_discharged` is a special case of
    `MathlibExt.Probability.Percolation.BurtonKeaneWanted.exists_mergeWitness_pos`, which drops the
    hypothesis `k ≠ ⊤`; `StatMech.Percolation.twoMeetBox`,
    `StatMech.Percolation.twoMeetBox_subset_mergeWitness`,
    `StatMech.Percolation.iEqLevel_subset_iUnion_twoMeetBox` and
    `StatMech.Percolation.exists_twoMeetBox_pos` were intermediate steps with no remaining use,
    whose counterparts in main are private to their module.
  - `Code/Percolation/CanonTrifProb.lean` →
    `MathlibExt.Probability.Percolation.BurtonKeane.EncounterCount`, whose module doc names this
    source among those it adapts. Its ported module
    `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CanonTrifProb` was removed:
    `StatMech.Percolation.ctp_measurableSet_isCanonicalTrifurcation` and
    `StatMech.Percolation.ctp_canonicalTrifurcationProb_const` have the same full types as
    `MathlibExt.Probability.Percolation.BurtonKeaneWanted.measurableSet_isEncounterPoint` and
    `MathlibExt.Probability.Percolation.BurtonKeaneWanted.measure_encounter_eq_origin`;
    `StatMech.Percolation.ctp_canonical_trifurcation_prob_eq_zero` follows from
    `MathlibExt.Probability.Percolation.BurtonKeaneWanted.measure_encounter_eq_zero` (for `d ≥ 1`;
    there is no encounter point at `d = 0`);
    `StatMech.Percolation.ctp_isCanonicalTrifurcation_shift`,
    `StatMech.Percolation.ctp_canonTcount_eq_sum_indicator` and
    `StatMech.Percolation.ctp_expected_canonTcount` were intermediate steps with no remaining use,
    whose counterparts in main are private to their module.
  Sources whose ported modules were removed (they have no row above). Their 56 modules, all from
  `Code/Walls/`, formed the old route to the Bernoulli Burton–Keane theorem on ℤ², which follows
  from main's `MathlibExt.Probability.Percolation.BurtonKeaneWanted.burton_keane_bernoulli`,
  `StatMech.Percolation.numInfiniteClusters_zero_or_one` and
  `MathlibExt.Probability.Percolation.BurtonKeaneWanted.bernoulli_lattice_ergodic`; no remaining
  module uses the route. One module stated the theorem itself; the other 55 were auxiliary to its
  proof. Besides the Bernoulli conclusions below, their declarations include 7 general-measure
  reductions, 23 status bundles and 154 graph lemmas, retired with the modules as steps of the route
  with no remaining use:
  - `Code/Walls/binsclosure.lean`: its module
    `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.SquareLatticeUniqueness` stated the
    theorem itself, `StatMech.Walls.bins_bk_unconditional` (for `d = 2` and `0 < p < 1`), whose
    exact statement follows from those three results;
  - 19 auxiliary sources whose modules also stated 32 Bernoulli Burton–Keane conclusions under
    further hypotheses of the route, each following from the same results without those hypotheses:
    `Code/Walls/bararmray.lean`, `Code/Walls/bauacyclicarm.lean`,
    `Code/Walls/bc109finiteenergy.lean`, `Code/Walls/bc120closure.lean`,
    `Code/Walls/bcl2close.lean`, `Code/Walls/bclclose.lean`, `Code/Walls/bcvcutvertex.lean`,
    `Code/Walls/bdecdecouple.lean`, `Code/Walls/belexpleaf.lean`,
    `Code/Walls/bfaforestassemble.lean`, `Code/Walls/bfefiniteenergy.lean`,
    `Code/Walls/bfinfinalclose.lean`, `Code/Walls/bfxtrifexist.lean`,
    `Code/Walls/bgctrifgraph.lean`, `Code/Walls/binsinsertion.lean`,
    `Code/Walls/bkgclassicalforest.lean`, `Code/Walls/bkwburtonkeane.lean`,
    `Code/Walls/blfboundaryleaf.lean`, `Code/Walls/brt2routing.lean`;
  - 36 auxiliary sources whose modules held intermediate steps only: `Code/Walls/baearmexist.lean`,
    `Code/Walls/baoallopen.lean`, `Code/Walls/bc111routing.lean`, `Code/Walls/bc115severance.lean`,
    `Code/Walls/bc117mergeproof.lean`, `Code/Walls/bc119recenter.lean`,
    `Code/Walls/bcaconcreteclose.lean`, `Code/Walls/bctconnectedtree.lean`,
    `Code/Walls/bfcfaithful.lean`, `Code/Walls/bfcforestacyclic.lean`,
    `Code/Walls/bfctfinitecount.lean`, `Code/Walls/bfggenuinecarrier.lean`,
    `Code/Walls/bfin2assemble.lean`, `Code/Walls/bfkforestbuild.lean`,
    `Code/Walls/bfkforestcount.lean`, `Code/Walls/bflleafclose.lean`, `Code/Walls/bftfinetrif.lean`,
    `Code/Walls/bgeexploration.lean`, `Code/Walls/bgf2faithcontract.lean`,
    `Code/Walls/bgf3armunion.lean`, `Code/Walls/bgfacyclicstep.lean`,
    `Code/Walls/bgnglobalcontract.lean`, `Code/Walls/bgtgenuineforest.lean`,
    `Code/Walls/bkmmerge.lean`, `Code/Walls/bmfmergefree.lean`, `Code/Walls/bof2leafcount.lean`,
    `Code/Walls/bpeprobcount.lean`, `Code/Walls/bpt2corridors.lean`,
    `Code/Walls/bptpartitioncount.lean`, `Code/Walls/briraysintree.lean`,
    `Code/Walls/bscsupercut.lean`, `Code/Walls/bsdsepdegree.lean`, `Code/Walls/bsgspantreegn.lean`,
    `Code/Walls/bskspanningtree.lean`, `Code/Walls/btrtrifnotion.lean`, `Code/Walls/bxpxpos.lean`.
  Ninety-two ported declarations were retired inside their modules in favour of declarations already
  in the root libraries or in Mathlib, or in another ported module; their users call the replacement
  instead (except where an entry says otherwise), and statements that mentioned a retired definition
  now mention its replacement. Unlike other declarations deleted inside surviving modules (last item
  below), they are listed here, grouped by how the replacement relates to the original; the
  pull-request description lists them too (original → replacement):
  - Same full type up to definitional equality (for definitions and instances, also a definitionally
    equal value):
    - `StatMech.FK.feu_wiredIV_isErgodic` (from `Code/FK/FKLimitsErgodicUncond.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.WiredLimitErgodicity`) →
      `StatMech.FK.cbk_wiredIV_isErgodic` (from `Code/FK/CrossBoxGeneralKeystone.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.WiredErgodicity`), which it only applied;
    - `StatMech.Sharpness.abbEdgeEquiv`, defined as `sym2Congr`, and its simp lemma
      `StatMech.Sharpness.abbEdgeEquiv_mk` (from `Code/Sharpness/ABBoundaryPhi.lean`, in
      `PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABBoundaryPhi`) →
      `StatMech.Lattice.sym2Congr` and `StatMech.Lattice.sym2Congr_mk` (from
      `Code/Lattice/PlanarDual.lean`, in `MathlibExt.Combinatorics.SimpleGraph.Lattice.PlanarDual`);
    - `StatMech.FK.coord` (from `Code/FK/RussoDerivative.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.RussoDerivative`) → `StatMech.FK.coordR` (from
      `Code/FK/RussoDerivativeBeta.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.RussoDerivativeBeta`, which `RussoDerivative`
      now imports), the same definition `if ω e then 1 else 0`;
    - `StatMech.Walls.jbw_bdEdgeSet` (from `Code/Walls/jbwbridge.lean`, in
      `PhyslibExt.CondensedMatter.IsingModel.KramersWannier.BridgeGap`) →
      `StatMech.Lattice.bdEdgeSet2` (from `Code/Lattice/FaceRegion.lean`, in
      `MathlibExt.Combinatorics.SimpleGraph.Lattice.FaceRegion`, which `BridgeGap` now imports), the
      set of unordered pairs with exactly one endpoint in `S`;
    - `StatMech.FK.closeAllOn` (from `Code/FK/CircuitLowerBound.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.CircuitLowerBound`) → `StatMech.FK.projOff`
      (from `Code/FK/FKDisjointBoxDomainMarkov.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.FKDisjointBoxDomainMarkov`); its lemmas
      `StatMech.FK.closeAllOn_of_mem`, `StatMech.FK.closeAllOn_of_not_mem`,
      `StatMech.FK.closeAllOn_setClosed` and `StatMech.FK.closeAllOn_setOpen` were removed with it
      and have no replacement: the two commutation facts that were still used are now proved
      locally;
    - `StatMech.FK.agreeWeightSum` and its positivity lemma `StatMech.FK.agreeWeightSum_pos` (from
      `Code/FK/CircuitLowerBound.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.CircuitLowerBound`) → `StatMech.FK.inducedFkZ`
      and `StatMech.FK.inducedFkZ_pos` (from `Code/FK/DomainMarkov.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.DomainMarkov`);
    - `StatMech.FK.falseBoundary` and its `DecidablePred` instance
      `StatMech.FK.instDecidablePredFalseBoundary` (from `Code/FK/OffCentreFreeDomination.lean`,
      where both were private, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.OffCentreFreeDomination`) →
      `StatMech.FK.bdp_noBdry` and its instance `StatMech.FK.instDecidablePredBdp_noBdry` (from
      `Code/FK/BulkDeviationProof.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.FreeTranslationInvariance`), the same predicate
      `fun _ => False`, with definitionally equal instances;
    - `StatMech.Percolation.IsCanonicalTrifurcation` (from
      `Code/Percolation/CanonicalTrifCount.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CanonicalTrifCount`) →
      `MathlibExt.Probability.Percolation.BurtonKeaneWanted.IsEncounterPoint` (in
      `MathlibExt.Probability.Percolation.BurtonKeane.EncounterCount`), the same predicate;
    - `StatMech.Percolation.cbk_canonical_trif_prob_eq_zero` (from
      `Code/Percolation/CanonBurtonKeane.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CanonBurtonKeane`) →
      `MathlibExt.Probability.Percolation.BurtonKeaneWanted.measure_encounter_eq_zero` (in
      `MathlibExt.Probability.Percolation.BurtonKeane.EncounterCount`); its helper lemma
      `StatMech.Percolation.cbk_boundary_succ_vol_tendsto` was removed with it and has no
      replacement: it had no other use;
    - `StatMech.Percolation.bkc_bernoulli_hasFiniteEnergyMerge` and
      `StatMech.Percolation.bkc_bernoulli_isErgodic` (from `Code/Percolation/BurtonKeaneClose.lean`,
      in `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BernoulliErgodicFiniteEnergy`) →
      `MathlibExt.Probability.Percolation.BurtonKeaneWanted.bernoulli_finiteEnergyMerge` and
      `MathlibExt.Probability.Percolation.BurtonKeaneWanted.bernoulli_lattice_ergodic` (in
      `MathlibExt.Probability.Percolation.BurtonKeane.FiniteModification`); their helper lemmas
      `StatMech.Percolation.bkc_infinitePi_disjoint_cylinder`,
      `StatMech.Percolation.bkc_projP_preimage_cylinder`,
      `StatMech.Percolation.bkc_infinitePi_map_piEquivPiSubtypeProd`,
      `StatMech.Percolation.bkc_pi_absolutelyContinuous_fin`,
      `StatMech.Percolation.bkc_pi_absolutelyContinuous_fintype`,
      `StatMech.Percolation.bkc_infinitePi_ac_of_finite_diff`, `StatMech.Percolation.bkc_factor_ac`
      and `StatMech.Percolation.bkc_smul_sym2_injective` were removed with them and have no
      replacement: they served only those two proofs (main's copies are private to their module);
      the instance `StatMech.Percolation.bkc_isProbMeasure_factor` was removed as a duplicate:
      type-class search finds the same instance without it;
    - `StatMech.Percolation.ava_origin_no_adj_removeSite` and
      `StatMech.Percolation.ava_connected_origin_eq` (from
      `Code/Percolation/AvoidingAttachment.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.AvoidingAttachment`) →
      `StatMech.Walls.bkm_origin_no_neighbour` and `StatMech.Walls.bkm_reachable_origin_eq` (from
      `Code/Walls/bkm_dccwitnessnezero.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CorridorWitnessRemoveSite`);
    - `StatMech.Percolation.arr_cluster_removeSite_origin`,
      `StatMech.Percolation.arr_cluster_removeSite_origin_finite` and
      `StatMech.Percolation.arr_witness_ne_zero` (from
      `Code/Percolation/AvoidingRoutingResidue.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.OriginAvoidingResidues`) →
      `StatMech.Walls.bkm_cluster_removeSite_origin_eq_singleton`,
      `StatMech.Walls.bkm_cluster_removeSite_origin_finite` and `StatMech.Walls.bkm_witness_ne_zero`
      (from `Code/Walls/bkm_dccwitnessnezero.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CorridorWitnessRemoveSite`);
    - `StatMech.Walls.arc_trifArmsRemoveSiteInfinite_of_classical` and
      `StatMech.Walls.bc47_isTrifurcation_of_classical` (from `Code/Walls/bc47trifarms.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClassicalTrifArms`) →
      `StatMech.Percolation.ctc2_armsRemoveSiteInfinite_of_canonical` and
      `StatMech.Percolation.ctc2_isTrifurcation_of_canonical` (from
      `Code/Percolation/CanonicalTrifCount.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CanonicalTrifCount`);
    - `StatMech.Walls.bc47_IsClassicalTrifurcation` (from `Code/Walls/bc47trifarms.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClassicalTrifArms`) →
      `MathlibExt.Probability.Percolation.BurtonKeaneWanted.IsEncounterPoint` (in
      `MathlibExt.Probability.Percolation.BurtonKeane.EncounterCount`), the same predicate;
    - `StatMech.Walls.bc47_R`, `StatMech.Walls.bc47_R_adj`, `StatMech.Walls.bc47_R_inj` and
      `StatMech.Walls.bc47_R_outside_box` (from `Code/Walls/bc47trifarms.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClassicalTrifArms`) →
      `StatMech.Percolation.arc_p`, `StatMech.Percolation.arc_p_adj`,
      `StatMech.Percolation.arc_p_inj` and `StatMech.Percolation.arc_p_outside_box` (from
      `Code/Percolation/ArmReachComponentClose.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmReachComponent`), the same sites
      and their lemmas;
    - `StatMech.Walls.bc48_classicalTrifProb_const` and
      `StatMech.Walls.bc48_measurableSet_isClassicalTrifurcation` (from
      `Code/Walls/bc48classical.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClassicalTrifCount`) →
      `MathlibExt.Probability.Percolation.BurtonKeaneWanted.measure_encounter_eq_origin` and
      `MathlibExt.Probability.Percolation.BurtonKeaneWanted.measurableSet_isEncounterPoint` (in
      `MathlibExt.Probability.Percolation.BurtonKeane.EncounterCount`);
    - `StatMech.Walls.bc63_CoarseArmEmbedding` and
      `StatMech.Walls.bc63_coarseTcount_le_boundary_of_armEmbedding` (from
      `Code/Walls/bc63coarseforest.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseArmForestCount`) →
      `StatMech.Walls.bc61_CoarseForestLeafCount` and
      `StatMech.Walls.bc61_coarseTcount_le_boundary_of_forest` (from
      `Code/Walls/bc61coarsebox.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseBoxUpperLines`); the lemmas
      `StatMech.Walls.bc63_coarseArmEmbedding_iff_forestLeafCount` and
      `StatMech.Walls.bc63_coarseForestLeafCount` were removed with `bc63_CoarseArmEmbedding` and
      have no replacement: they only related it to `bc61_CoarseForestLeafCount` (an `Iff.rfl` and an
      identity map between definitionally equal sides);
    - `StatMech.Walls.bc63_coarseArmEmbedding_star` (from `Code/Walls/bc63coarseforest.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseArmForestCount`) →
      `StatMech.Walls.bc63_coarseForestLeafCount_star` (from `Code/Walls/bc63coarseforest.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseArmForestCount`);
    - `StatMech.Walls.bc63_infiniteClusters_top_null_of_armEmbedding_route` (from
      `Code/Walls/bc63coarseforest.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseArmForestCount`) →
      `StatMech.Walls.bc62_infiniteClusters_top_null_of_forest_route` (from
      `Code/Walls/bc62coarseclose.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseTrifRemoveSites`);
    - `StatMech.Walls.bc54_classicalTrif_prob_eq_zero` (from `Code/Walls/bc54coarse.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseBoundaryTrifCount`) →
      `MathlibExt.Probability.Percolation.BurtonKeaneWanted.measure_encounter_eq_zero` (in
      `MathlibExt.Probability.Percolation.BurtonKeane.EncounterCount`);
    - `StatMech.Walls.bc65_ConnectedCoarseForest` and
      `StatMech.Walls.bc65_coarseTcount_le_boundary_of_connectedForest` (from
      `Code/Walls/bc65connected.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseForestConnected`) →
      `StatMech.Walls.bc61_CoarseForestLeafCount` and
      `StatMech.Walls.bc61_coarseTcount_le_boundary_of_forest` (from
      `Code/Walls/bc61coarsebox.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseBoxUpperLines`); the lemmas
      `StatMech.Walls.bc65_coarseArmEmbedding_of_connectedForest` and
      `StatMech.Walls.bc65_connectedCoarseForest_iff_armEmbedding` were removed with
      `bc65_ConnectedCoarseForest` and have no replacement: they only related it to
      `bc63_CoarseArmEmbedding` (an identity map and an `Iff.rfl` between definitionally equal
      sides);
    - `StatMech.Walls.bc65_connectedForest_of_boundaryInjection` (from
      `Code/Walls/bc65connected.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseForestConnected`) →
      `StatMech.Walls.bc64_coarseArmEmbedding_of_boundaryInjection` (from
      `Code/Walls/bc64coarseembed.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseStarForestEmbedding`);
    - `StatMech.Walls.bc65_infiniteClusters_top_null_of_connectedForest_route` (from
      `Code/Walls/bc65connected.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseForestConnected`) →
      `StatMech.Walls.bc62_infiniteClusters_top_null_of_forest_route` (from
      `Code/Walls/bc62coarseclose.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseTrifRemoveSites`);
    - `StatMech.Walls.bc57_pt` (from `Code/Walls/bc57coarsetrif.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseTrifNeighbourReach`) →
      `StatMech.Lattice.faceCorner00` (from `Code/Lattice/JordanZ2.lean`, in
      `MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanZ2`), the same site; its injectivity lemma
      `StatMech.Walls.bc57_pt_inj` was removed with it and has no replacement: it was unused;
    - `StatMech.Walls.bc84_upperLines_coarseTrif_and_top` (from `Code/Walls/bc84leafboundary.lean`,
      in `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.FiberLeafBoundary`) →
      `StatMech.Walls.bc78_upperLines_coarseTrif` (from `Code/Walls/bc78mergedichotomy.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseMergeDichotomy`), the same
      statement; it was unused;
    - `StatMech.Walls.bc69_box_zero_mem` (from `Code/Walls/bc69count.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GlobalForestLeafCount`) →
      `StatMech.FK.ocs_zero_mem_box` (from `Code/FK/OffCentreSandwichProof.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.OffCentreSandwich`), the same statement; its
      one-line proof is inlined at its two uses rather than importing
      `PhyslibExt.StatisticalMechanics.RandomCluster.OffCentreSandwich`, which would enlarge the
      toolkit's import closure and change the decidability instances in the values of two exposed
      definitions;
    - `StatMech.Walls.bc101_residue_is_boundary_injection` (from `Code/Walls/bc101mengergap.lean`,
      in `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.MengerGapThreeArms`) →
      `StatMech.Walls.bc64_coarseArmEmbedding_of_boundaryInjection` (from
      `Code/Walls/bc64coarseembed.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseStarForestEmbedding`), once
      `bc63_CoarseArmEmbedding` and `bc65_ConnectedCoarseForest` are replaced by
      `bc61_CoarseForestLeafCount`;
    - `StatMech.Percolation.canonical_trifurcation_at_origin_pos_of_patternAC` (from
      `Code/Percolation/TrifurcationPatternMeasure.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.TrifurcationPatternMeasure`) →
      `MathlibExt.Probability.Percolation.BurtonKeaneWanted.measure_encounter_pos_of_infinite_count`
      (in `MathlibExt.Probability.Percolation.BurtonKeane.EncounterConstruction`), whose statement
      differs only in using `StatMech.FK.setPattern`, which is definitionally main's `setPattern`;
    - `StatMech.OSSS.FamilyEqzzzResolution.wired_box_theta_tendsto` (from
      `Code/OSSS/FamilyEqzzzResolution.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveFamilyCovLower`) →
      `StatMech.FK.boxBoundaryConnProfile_tendsto` (from `Code/FK/WiredDomChain.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.WiredDomChain`), which it only applied; it had
      no users;
    - `StatMech.OSSS.FKSharpnessWeightedSelectedLaws.weightedOpenTolerance` (from
      `Code/OSSS/FKSharpnessWeightedSelectedLaws.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedSelectedLaws`) →
      `StatMech.FK.reducedDensity` (from `Code/FK/ComparisonHolley.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.ComparisonHolley`), the same definition
      `p / (p + q * (1 - p))`; `weightedOpenTolerance_pos` stays, stated for `FK.reducedDensity`;
    - `StatMech.TwoDim.zbd_measurableSet_connectedWithin` (from `Code/TwoDim/ZhangBKData.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.ZhangBKData`) →
      `StatMech.RSW.Box.measurableSet_connectedWithin` (from `Code/RSW/Defs.lean`, in
      `MathlibExt.Probability.Percolation.RSW.Defs`);
    - the instance `StatMech.FK.PeriodicPlanar.triHexTorusNeZero` (from
      `Code/FK/TriHexTorusDuality.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.TriHex.TorusDuality`) → the instance
      `StatMech.Onsager.instNeZeroOfFact` (from `Code/Onsager/Torus.lean`, in
      `PhyslibExt.CondensedMatter.IsingModel.Onsager.Torus`, which `TorusDuality` now imports);
  - Special cases of a more general declaration (the original statement is an instance of it):
    - `StatMech.Sharpness.BackboneP2CoordinateReindex.edgeFinset_subset` (from
      `Code/Sharpness/BackboneP2CoordinateReindex.lean`, in
      `PhyslibExt.CondensedMatter.IsingModel.Sharpness.Backbone.P2CoordinateReindex`) → Mathlib's
      `SimpleGraph.edgeFinset_mono` (in `Mathlib.Combinatorics.SimpleGraph.Finite`), which needs
      only `Fintype` instances on the two edge sets;
    - `StatMech.FK.card_connectedComponent_antitone` (from `Code/FK/IndexedBoundaryCondition.lean`,
      in `PhyslibExt.StatisticalMechanics.RandomCluster.IndexedBoundaryCondition`) → Mathlib's
      `SimpleGraph.ConnectedComponent.card_le_card_of_le` (in
      `Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite`), which needs only `[Finite V]`;
  - Restatements of an existing declaration up to a coercion or a rearrangement (the original
    statement follows from it by a short argument):
    - `StatMech.Walls.jbw_mem_bdEdgeSet` (from `Code/Walls/jbwbridge.lean`, in
      `PhyslibExt.CondensedMatter.IsingModel.KramersWannier.BridgeGap`) →
      `StatMech.Lattice.mem_bdEdgeSet2` (from `Code/Lattice/FaceRegion.lean`, in
      `MathlibExt.Combinatorics.SimpleGraph.Lattice.FaceRegion`), which states it for pairs
      `s(x, y)` (for an arbitrary pair, membership in `bdEdgeSet2 S` is `bdEdge S` by `Iff.rfl`);
    - `StatMech.FK.tendsto_probabilityMeasure_real_of_isClopen` (from `Code/FK/FreeDLRKernel.lean`,
      in `PhyslibExt.StatisticalMechanics.RandomCluster.FreeDLRKernel`) → Mathlib's
      `MeasureTheory.ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto` (in
      `Mathlib.MeasureTheory.Measure.Portmanteau`), which states the limit in `ℝ≥0`; the original
      follows with `NNReal.tendsto_coe` and `ProbabilityMeasure.measureReal_eq_coe_coeFn`;
    - `StatMech.FK.ocd_condFreeProb_innerRestrict_ge` (from `Code/FK/OffCentreFreeDomination.lean`,
      in `PhyslibExt.StatisticalMechanics.RandomCluster.OffCentreFreeDomination`) →
      `StatMech.FK.bdp_condBcProb_innerRestrict_ge` (from `Code/FK/BulkDeviationProof.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.FreeTranslationInvariance`), with the same
      hypotheses and inequality, written with `≤` rather than `≥`, and with the two graphs and the
      embedding as implicit rather than explicit arguments;
    - `StatMech.FK.fkProb_fkgLattice` (from `Code/FK/PositiveAssociation.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.PositiveAssociation`) →
      `StatMech.FK.fkProb_FKGLatticeCondition` (from `Code/FK/FKG.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.FKG`), which states `FKGLatticeCondition`, the
      same inequality with the right-hand factors in the other order;
  - Conditional results whose conclusion existing declarations prove without the extra hypotheses
    (the original statement follows from them):
    - Twelve Bernoulli Burton–Keane conclusions, each stating uniqueness of the infinite cluster for
      Bernoulli percolation under further hypotheses of its route → main's
      `MathlibExt.Probability.Percolation.BurtonKeaneWanted.burton_keane_bernoulli` (in
      `MathlibExt.Probability.Percolation.BurtonKeane`),
      `MathlibExt.Probability.Percolation.BurtonKeaneWanted.bernoulli_lattice_ergodic` (in
      `MathlibExt.Probability.Percolation.BurtonKeane.FiniteModification`) and
      `StatMech.Percolation.numInfiniteClusters_zero_or_one` (from
      `Code/Percolation/BKUniqueness2.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeaneZeroOrOne`), which prove the
      conclusion without those hypotheses:
      - `StatMech.Walls.bc50_burton_keane_bernoulli_of_armForest` and
        `StatMech.Walls.bc50_burton_keane_bernoulli_of_armForest_routingCover` (from
        `Code/Walls/bc50arminjection.lean`, in
        `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmInjectionCount`);
      - `StatMech.Walls.bc56_burton_keane_bernoulli_of_reachesNbr` (from
        `Code/Walls/bc56menger.lean`, in
        `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.AxisNeighbourMenger`);
      - `StatMech.Walls.bc55_burton_keane_bernoulli_of_boxMenger` and
        `StatMech.Walls.bc55_burton_keane_bernoulli_of_routingCover` (from
        `Code/Walls/bc55route.lean`, in
        `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.BoxMengerRoute`);
      - `StatMech.Walls.bc49_burton_keane_bernoulli_of_route` and
        `StatMech.Walls.bc49_burton_keane_bernoulli_of_routingCover` (from
        `Code/Walls/bc49finiteenergy.lean`, in
        `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClassicalPrecursorFiniteEnergy`);
      - `StatMech.Walls.bc48_burton_keane_bernoulli_classical` and
        `StatMech.Walls.bc48_burton_keane_bernoulli_of_classicalInjection` (from
        `Code/Walls/bc48classical.lean`, in
        `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClassicalTrifCount`);
      - `StatMech.Walls.bc54_burton_keane_bernoulli` (from `Code/Walls/bc54coarse.lean`, in
        `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoarseBoundaryTrifCount`);
      - `StatMech.Walls.bc59_burton_keane_bernoulli_of_hasCorridors` (from
        `Code/Walls/bc59corridors.lean`, in
        `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.OriginCorridors`);
      - `StatMech.Walls.bc58_burton_keane_bernoulli_of_originTrifModification` (from
        `Code/Walls/bc58wholebox.lean`, in
        `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.WholeBoxOpenTrif`);
  - Equivalent under the probability assumption their statements already make, but neither
    definitionally nor in general:
    - `StatMech.FK.PeriodicPlanar.IsFKG` (from `Code/FK/PeriodicPlanarSheffield.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.Basic`) →
      `StatMech.Universality.PositivelyAssociated` (from `Code/Universality/Defs.lean`, in
      `MathlibExt.Probability.Percolation.Universality.Defs`), equivalent to it under the
      probability-measure assumption, by
      `StatMech.Universality.positivelyAssociated_iff_of_isProbabilityMeasure`, but not in general
      (twice a Dirac mass satisfies `PositivelyAssociated` but not the original inequality); the
      declarations that used it concern probability measures and now assume `PositivelyAssociated`,
      except `StatMech.FK.PeriodicPlanar.not_fkg_implies_increasing_event_orientation_comparison`,
      which keeps its unrestricted `∀ μ` and writes the original inequality out instead;
    - `StatMech.FK.PeriodicPlanar.IsFKG.inter_decreasing` (from
      `Code/FK/PeriodicPlanarSheffieldExclusion.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.TemplateCrossings`) →
      `StatMech.Universality.PositivelyAssociated.decreasing` (from
      `Code/Universality/RSWStrip.lean`, in
      `MathlibExt.Probability.Percolation.Universality.RSWStrip`), the same bound for decreasing
      events, for the probability measures both assume, once the hypothesis is transported by that
      equivalence;
    - `StatMech.FK.PeriodicPlanar.measurable_sqrt_trick` (from
      `Code/FK/PeriodicPlanarSheffield.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.Basic`) →
      `StatMech.Universality.rsw_sqrt_trick` (from `Code/Universality/RSWStrip.lean`, in
      `MathlibExt.Probability.Percolation.Universality.RSWStrip`), the same square-root bound, for
      the probability measures both assume, once the hypothesis is transported;
      `four_event_sqrt_trick` and `four_event_max_tendsto_one` stay, now assuming
      `PositivelyAssociated`, since main's four-event form `StatMech.TwoDim.zhg_sqrt_trick_four`
      assumes equal probabilities;
  - Definitions equal only extensionally, not definitionally (statements that used the original are
    now stated with the replacement):
    - `StatMech.Ising.kwg_deleteVertexGraph` (from `Code/Ising/KWGeometricDual.lean`, in
      `PhyslibExt.CondensedMatter.IsingModel.KramersWannier.GeometricDual`) → Mathlib's
      `SimpleGraph.deleteIncidenceSet` (in `Mathlib.Combinatorics.SimpleGraph.DeleteEdges`), the
      same graph: its adjacency is `G.Adj x y ∧ x ≠ v ∧ y ≠ v` by
      `SimpleGraph.deleteIncidenceSet_adj`; `kwg_minimalEven_nonOuter_reachable` and
      `kwg_minimalEvenFinset_nonOuter_reachable` are now stated with it;
    - `StatMech.Walls.bc89_GenuineTrif` (from `Code/Walls/bc89genuinetrifae.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GenuineTrifAlmostSure`) →
      `MathlibExt.Probability.Percolation.BurtonKeaneWanted.IsEncounterPoint` (in
      `MathlibExt.Probability.Percolation.BurtonKeane.EncounterCount`), equal to it as a predicate
      (by function and propositional extensionality) but not definitionally: its extra clause, that
      each of the three neighbours differs from `x`, follows from adjacency; the lemmas
      `StatMech.Walls.bc90_genuineTrif_iff_canonical` and
      `StatMech.Walls.bc90_canonical_of_genuineTrif` (from `Code/Walls/bc90boxopenforest.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GenuineBoxOpenForest`) were removed
      with it and have no replacement: once it is replaced they state `A ↔ A` and `A → A`, and the
      two uses of the second now pass the hypothesis directly;
    - `StatMech.Walls.bc89_genuineTrifFinset` and `StatMech.Walls.bc89_genuineTcount` (from
      `Code/Walls/bc89genuinetrifae.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.GenuineTrifAlmostSure`) →
      `StatMech.Walls.bc48_classicalTrifFinset` and `StatMech.Walls.bc48_Tcount_classical` (from
      `Code/Walls/bc48classical.lean`, in
      `PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClassicalTrifCount`), the same
      finset, by `Finset.filter_congr` from that equality, and the same count, by congruence of
      `card`; neither is definitionally equal, and `bc48_Tcount_classical` takes `d` explicitly.
- `Atlas/StatisticalMechanics/Code/RSW/BoxCrossingCapstone.lean` (second round). The ported
  capstone's hypothesis unfolded to its advertised box-crossing conclusion, so it proved nothing
  beyond assuming the result; the module was removed during cleanup. The underlying RSW
  comparison material remains in `MathlibExt.Probability.Percolation.RSW.BoxCrossing` and
  `MathlibExt.Probability.Percolation.RSW.P5Equivalences`.
- `Atlas/StatisticalMechanics/Code/TwoDim/Kesten.lean` (second round). The ported module's
  `pc_le_half` was strictly subsumed by `kesten_pc_le_half` in
  `MathlibExt.Probability.Percolation.TwoDimensional.KestenPcLeHalf`: identical conclusion and
  the same `cross`, `hmono`, `hdualHalf`, and `hdecayToZero` inputs, with sharpness taken from
  the proved `sharp_phase_transition` instead of as hypotheses. The duplicate proof, its smoke
  test, and the ledger row were removed; use `kesten_pc_le_half`.
- `Atlas/StatisticalMechanics/Code/Lattice/WindingWitnessClose.lean` (second round). Its ported
  module, `MathlibExt.Combinatorics.SimpleGraph.Lattice.WindingWitnessOfExterior`, stated
  winding-witness results under an exterior-connectivity hypothesis with no validated instance:
  the hypothesis fails for the unit cell (`exc_oldExteriorConnected_false`), and no test exercised
  the conditional declarations. The module and its test were removed. Use
  `MathlibExt.Combinatorics.SimpleGraph.Lattice.ExteriorWindingWitness`, which states the
  inclusion and winding-witness results under the corrected hypotheses
  `exc_OffSupportReachesExterior` and `exc_SupportOddInK`; the unconditional unit-cell witness is
  `wei_unitCell_windingWitness` in
  `MathlibExt.Combinatorics.SimpleGraph.Lattice.WindingEarInduction`.
- First round: no ported module was deleted as a whole. Two pairs of source files were merged into
  one module each, and both sources of each pair appear in the first-round table:
  - `Code/FK/EdgeConfigZ.lean` and `Code/Walls/fkc_rqbulkfraction.lean` →
    `PhyslibExt.StatisticalMechanics.RandomCluster.EdgePartitionFunction`;
  - `Code/Ising/EvenSubgraphDecomp.lean` and `Code/Ising/KWClosedWalkParity.lean` →
    `PhyslibExt.CondensedMatter.IsingModel.KWClosedWalkParity`.
- Declarations deleted inside surviving modules during the port (duplicates of Mathlib or of
  earlier ports, and declarations whose hypotheses were proved unsatisfiable) are listed in the
  pull-request descriptions, not here. Duplicates retired after the port are listed under
  [Declarations retired after the port](#declarations-retired-after-the-port).

## Declarations retired after the port

These declarations of second-round modules restated declarations already in the root libraries and
were removed after the port. Their modules stay, and the rows and counts above are unchanged. Use
the declaration in the last column instead; except where noted, it has the same statement.

| Retired declaration | Module | Use instead |
| --- | --- | --- |
| `StatMech.Lattice.icc_offComplGraph` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OffWalkInducedGraph` | `StatMech.Lattice.fcb_offComplGraph`, definitionally the same graph |
| `StatMech.Lattice.icc_offComplGraph_eq_fcb_offComplGraph` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OffWalkInducedGraph` | nothing: it stated `icc_offComplGraph Vc = fcb_offComplGraph Vc`, by `rfl` |
| `StatMech.Lattice.icc_offComplGraph_adj` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.OffWalkInducedGraph` | `StatMech.Lattice.fcb_offComplGraph_adj` (`@[simp]`); with `offSupport Vc` on the right-hand side, `Iff.rfl` |
| `StatMech.Probability.mfp2_master_half_via_perCoord` | `CSLibExt.Complexity.BooleanFunctions.KKL.MasterFamilyHighNoise` | `StatMech.Probability.hcq_smallDelta_p_half` |
| `StatMech.Universality.fci_face_adj_left` | `MathlibExt.Probability.Percolation.Universality.FrameChangeIso` | `StatMech.Lattice.latAdj_left` |
| `StatMech.Universality.fci_face_adj_right` | `MathlibExt.Probability.Percolation.Universality.FrameChangeIso` | `StatMech.Lattice.latAdj_right` |
| `StatMech.Probability.mil_indicator_sq` | `CSLibExt.Complexity.BooleanFunctions.KKL.BKKKLMeanInfl` | `StatMech.Probability.klo_indicator_sq` |
| `StatMech.Lattice.exc_farLeft_mem_exterior` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.ExteriorConnected` | `StatMech.Lattice.axisFarLeft_mem_exterior` |
| `StatMech.Lattice.unitWt_negx` | `MathlibExt.Combinatorics.SimpleGraph.Lattice.ExtremeCell` | `StatMech.Lattice.unitWt_mx` |

`StatMech.Lattice.icc_induce_reachable_iff`, `StatMech.Lattice.icc_mem_offSupportComponent_iff` and
`StatMech.Lattice.icc_components_distinct` keep their names; they are now stated with
`fcb_offComplGraph`.

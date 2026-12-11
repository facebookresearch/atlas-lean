/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExtTest.GameTheory.StrategicFormExercises.PayoffTables
import MathlibExtTest.GameTheory.StrategicFormExercises.MixedDominance
import MathlibExtTest.GameTheory.StrategicFormExercises.IteratedDeletion
import MathlibExtTest.GameTheory.StrategicFormExercises.BeliefsAndBestReplies
import MathlibExtTest.GameTheory.StrategicFormExercises.IndependentMixtures
import MathlibExtTest.GameTheory.StrategicFormExercises.SupportVerification
import MathlibExtTest.GameTheory.StrategicFormExercises.ExistenceNotUniqueness
import MathlibExtTest.GameTheory.StrategicFormExercises.CorrelationObedience

/-!
# Exercise clients for simultaneous-move games, weeks 1–8

All declarations live in the namespace `MathlibExtTest.GameTheory.StrategicFormExercises`.

1. `PayoffTables`: payoff tables, best replies, pure Nash equilibria and the cost view.
2. `MixedDominance`: strict and weak dominance by pure actions and by mixtures.
3. `IteratedDeletion`: weak and strict deletion steps and terminal states.
4. `BeliefsAndBestReplies`: best replies to beliefs; correlated versus independent beliefs.
5. `IndependentMixtures`: product weights and expected payoffs.
6. `SupportVerification`: mixed Nash equilibria checked by support conditions.
7. `ExistenceNotUniqueness`: Nash's theorem, uniqueness failures and the empty-action case.
8. `CorrelationObedience`: correlated equilibria and obedience.
-/

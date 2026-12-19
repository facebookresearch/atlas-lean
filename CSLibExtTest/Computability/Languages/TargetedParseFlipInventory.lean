/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.TargetedParseFlipInventory
public meta import CSLibExt.Computability.Languages.TargetedParseFlipInventory

open FlipInventory BinaryTree Polynomial
private def twig := node true nil nil
private def skew := node false twig nil
example : play twig (true,(),())=(twig,1) := rfl
example : play skew (true,(true,(),()),())=(node false nil twig,2) := rfl
example : poly skew twig=0 := by simp [skew,twig,poly]
example : poly twig twig=1+X := by simp [twig,poly]

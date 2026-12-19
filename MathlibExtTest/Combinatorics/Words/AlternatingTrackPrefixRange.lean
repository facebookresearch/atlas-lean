/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.AlternatingTrackPrefixRange
public meta import MathlibExt.Combinatorics.Words.AlternatingTrackPrefixRange

open AlternatingTracks
#guard need [false,true,true,true,false] == (2,1)
#guard need [true,false,true,false] == (1,0)
#guard need [] == (0,0)
private def w := [false,true,true,true,false]
example : IsLeast {n | ∃ S : Finset (Fin n),Serve S w} 3 := (rangeLaw w).2.2.2
#guard need [false,false,false] == (0,3)

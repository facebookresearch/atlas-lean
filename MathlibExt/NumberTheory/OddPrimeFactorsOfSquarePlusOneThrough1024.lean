/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factors
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SquarePlusOne
/-- **Indices** $0\le i<1024$, standing for $n=i+1$. -/
public abbrev I := Fin 1024
/-- **The integer $n$** for the index $i$: $n=i+1$, so $1\le n\le1024$. -/
public def arg (i : I) := i.val+1
/-- **The value $n^2+1$** at the index $i$. -/
public def value (i : I) := (arg i)^2+1
private def flPart0 : Array (List ℕ) := #[[2],[5],[2,5],[17],[2,13],[37],[2,5,5],[5,13],[2,
    41],[101],[2,61],[5,29],[2,5,17],
    [197],[2,113],[257],[2,5,29],[5,5,13],[2,181],[401],[2,13,17],[5,97],[2,5,53],[577],
    [2,313],[677],[2,5,73],[5,157],[2,421],[17,53],[2,13,37],[5,5,41]]
private def flPart1 : Array (List ℕ) := #[[2,5,109],[13,89],[2,613],[1297],[2,5,137],[5,17,
    17],[2,761],[1601],[2,29,29],[5,353],
    [2,5,5,37],[13,149],[2,1013],[29,73],[2,5,13,17],[5,461],[2,1201],[41,61],[2,1301],
    [5,541],[2,5,281],[2917],[2,17,89],[3137],[2,5,5,5,13],[5,673],[2,1741],[13,277],
    [2,1861],[5,769],[2,5,397],[17,241]]
private def flPart2 : Array (List ℕ) := #[[2,2113],[4357],[2,5,449],[5,5,5,37],[2,2381],[13,
    13,29],[2,2521],[5,17,61],
    [2,5,13,41],[5477],[2,29,97],[53,109],[2,5,593],[5,1217],[2,3121],[37,173],[2,17,193],
    [5,5,269],[2,5,13,53],[7057],[2,3613],[13,569],[2,5,757],[5,1549],[2,17,233],[8101],
    [2,41,101],[5,1693],[2,5,5,173],[8837],[2,4513],[13,709]]
private def flPart3 : Array (List ℕ) := #[[2,5,941],[5,17,113],[2,13,13,29],[73,137],[2,5101],
    [5,2081],[2,5,1061],[29,373],
    [2,37,149],[17,661],[2,5,5,229],[5,2333],[2,13,457],[12101],[2,61,101],[5,13,193],
    [2,5,1277],[41,317],[2,17,389],[13457],[2,5,37,37],[5,5,557],[2,73,97],[14401],
    [2,7321],[5,13,229],[2,5,17,89],[15377],[2,13,601],[15877],[2,5,1613],[5,29,113]]
private def flPart4 : Array (List ℕ) := #[[2,53,157],[16901],[2,8581],[5,5,17,41],[2,5,29,61],
    [17957],[2,13,701],[53,349],
    [2,5,1877],[5,13,293],[2,9661],[17,1153],[2,9941],[5,37,109],[2,5,5,409],[89,233],
    [2,10513],[21317],[2,5,2161],[5,13,337],[2,17,653],[22501],[2,13,877],[5,4621],
    [2,5,2341],[37,641],[2,41,293],[24337],[2,5,5,17,29],[5,4993],[2,12641],[25601]]
private def flPart5 : Array (List ℕ) := #[[2,13,997],[5,29,181],[2,5,2657],[13,2069],[2,
    13613],[17,1621],[2,5,2789],[5,5,1129],
    [2,14281],[28901],[2,14621],[5,61,97],[2,5,41,73],[13,17,137],[2,15313],[30977],
    [2,5,13,241],[5,6337],[2,37,433],[32401],[2,16381],[5,5,5,5,53],[2,5,17,197],[33857],
    [2,109,157],[29,1193],[2,5,13,269],[5,7069],[2,53,337],[13,2777],[2,17,29,37],
    [5,73,101]]
private def flPart6 : Array (List ℕ) := #[[2,5,5,5,149],[61,617],[2,19013],[41,937],[2,5,
    3881],[5,7841],[2,19801],[13,17,181],
    [2,20201],[5,8161],[2,5,13,317],[41617],[2,21013],[42437],[2,5,5,857],[5,17,509],
    [2,21841],[44101],[2,113,197],[5,89,101],[2,5,13,349],[41,1117],[2,29,797],[13,37,97],
    [2,5,17,277],[5,5,1901],[2,23981],[29,1669],[2,24421],[5,9857],[2,5,4973],[50177]]
private def flPart7 : Array (List ℕ) := #[[2,17,1489],[13,3929],[2,5,5153],[5,37,281],[2,13,
    2017],[52901],[2,26681],[5,5,2153],
    [2,5,61,89],[17,3221],[2,53,521],[55697],[2,5,41,137],[5,11329],[2,13,13,13,13],
    [57601],[2,113,257],[5,13,17,53],[2,5,5,1181],[29,2053],[2,30013],[73,829],[2,5,6101],
    [5,12301],[2,29,1069],[62501],[2,17,17,109],[5,13,977],[2,5,37,173],[149,433],
    [2,13,41,61],[65537]]
private def flPart8 : Array (List ℕ) := #[[2,5,5,1321],[5,13313],[2,17,1973],[67601],[2,
    34061],[5,13729],[2,5,6917],[69697],
    [2,13,37,73],[173,409],[2,5,7129],[5,5,13,13,17],[2,97,373],[72901],[2,36721],
    [5,14797],[2,5,29,257],[193,389],[2,37813],[17,4481],[2,5,7673],[5,13,29,41],
    [2,38921],[78401],[2,13,3037],[5,5,3181],[2,5,8009],[80657],[2,17,2389],[157,521],
    [2,5,8237],[5,53,313]]
private def flPart9 : Array (List ℕ) := #[[2,41761],[37,2273],[2,13,3257],[5,17053],[2,5,5,17,
    101],[13,61,109],[2,53,821],
    [41,2137],[2,5,8821],[5,17761],[2,44701],[90001],[2,89,509],[5,17,29,37],[2,5,9181],
    [13,7109],[2,193,241],[93637],[2,5,5,5,13,29],[5,18973],[2,47741],[17,5653],
    [2,137,353],[5,19469],[2,5,97,101],[98597],[2,49613],[61,1637],[2,5,13,773],
    [5,5,5,809],[2,17,41,73],[13,7877]]
private def flPart10 : Array (List ℕ) := #[[2,51521],[5,89,233],[2,5,10433],[113,929],[2,
    52813],[106277],[2,5,17,17,37],
    [5,21517],[2,54121],[13,8377],[2,29,1889],[5,5,4409],[2,5,13,853],[281,397],[2,56113],
    [17,29,229],[2,5,41,277],[5,73,313],[2,37,1553],[115601],[2,53,1097],[5,149,157],
    [2,5,5,13,181],[17,6961],[2,59513],[13,9209],[2,5,12041],[5,53,457],[2,60901],
    [122501],[2,229,269],[5,24781]]
private def flPart11 : Array (List ℕ) := #[[2,5,17,733],[113,1109],[2,61,1033],[13,9749],[2,5,
    5,2549],[5,25633],[2,13,4957],
    [29,41,109],[2,17,3833],[5,26209],[2,5,13177],[37,3581],[2,29,2297],[97,1381],
    [2,5,13469],[5,5,5417],[2,13,5237],[17,8053],[2,68821],[5,13,2129],[2,5,13913],
    [137,1021],[2,70313],[37,3821],[2,5,61,233],[5,17,41,41],[2,71821],[197,733],
    [2,181,401],[5,5,13,449],[2,5,14669],[147457]]
private def flPart12 : Array (List ℕ) := #[[2,13,5701],[148997],[2,5,17,881],[5,30109],[2,29,
    2609],[89,1709],[2,76441],
    [5,73,421],[2,5,5,3089],[29,53,101],[2,13,17,353],[156817],[2,5,15761],[5,13,2437],
    [2,79601],[160001],[2,37,41,53],[5,32321],[2,5,109,149],[17,9601],[2,82013],[164837],
    [2,5,5,3313],[5,13,13,197],[2,83641],[97,1733],[2,13,73,89],[5,17,1997],[2,5,37,461],
    [101,1697],[2,86113],[61,2837]]
private def flPart13 : Array (List ℕ) := #[[2,5,17389],[5,5,29,241],[2,41,2141],[176401],[2,
    13,17,401],[5,35617],[2,5,29,617],
    [13,13829],[2,90313],[173,1049],[2,5,18233],[5,36637],[2,17,5413],[184901],
    [2,293,317],[5,5,5,1493],[2,5,18749],[13,14489],[2,94613],[190097],[2,5,13,13,113],
    [5,17,37,61],[2,173,557],[193601],[2,97241],[5,41,953],[2,5,5,5,5,157],[197137],
    [2,99013],[17,11701],[2,5,13,29,53],[5,137,293]]
private def flPart14 : Array (List ℕ) := #[[2,100801],[13,37,421],[2,101701],[5,29,1409],[2,5,
    20521],[53,3889],[2,17,6089],
    [269,773],[2,5,5,4177],[5,41953],[2,105341],[13,41,397],[2,106261],[5,42689],
    [2,5,13,17,97],[215297],[2,73,1481],[217157],[2,5,113,193],[5,5,8761],[2,109,1009],
    [220901],[2,110921],[5,17,2621],[2,5,13,1721],[224677],[2,37,3049],[13,29,601],
    [2,5,61,373],[5,45697],[2,89,1289],[17,13553]]
private def flPart15 : Array (List ℕ) := #[[2,29,3989],[5,5,9293],[2,5,41,569],[73,3209],[2,
    337,349],[13,18169],[2,5,37,641],
    [5,47629],[2,13,17,541],[240101],[2,149,809],[5,48413],[2,5,5,4861],[277,881],
    [2,101,1213],[246017],[2,5,17,1453],[5,193,257],[2,13,61,157],[53,53,89],[2,41,3061],
    [5,13,3877],[2,5,25301],[389,653],[2,29,4397],[17,15061],[2,5,5,53,97],[5,51613],
    [2,281,461],[29,8969],[2,137,953],[5,13,37,109]]
private def flPart16 : Array (List ℕ) := #[[2,5,26317],[17,15541],[2,13,101,101],[449,593],[2,
    5,26729],[5,5,10733],[2,134681],
    [317,853],[2,135721],[5,54497],[2,5,17,1609],[37,41,181],[2,13,10601],[337,821],
    [2,5,27773],[5,13,4289],[2,139921],[257,1093],[2,17,8293],[5,5,11321],[2,5,28409],
    [29,9833],[2,143113],[287297],[2,5,28837],[5,13,61,73],[2,29,5009],[17,17,1009],
    [2,13,11257],[5,41,1433],[2,5,5,5897],[295937]]
private def flPart17 : Array (List ℕ) := #[[2,148513],[241,1237],[2,5,29921],[5,17,3533],[2,
    37,4073],[113,2677],[2,13,11677],
    [5,149,409],[2,5,53,577],[13,23609],[2,233,661],[309137],[2,5,5,5,17,73],[5,62273],
    [2,156241],[53,61,97],[2,37,4253],[5,181,349],[2,5,29,1093],[13,24469],[2,17,41,229],
    [457,701],[2,5,13,2473],[5,5,5,29,89],[2,161881],[324901],[2,163021],[5,65437],
    [2,5,32833],[17,19381],[2,165313],[331777]]
private def flPart18 : Array (List ℕ) := #[[2,5,13,13,197],[5,109,613],[2,167621],[13,113,
    229],[2,168781],[5,5,17,797],
    [2,5,41,829],[341057],[2,137,1249],[37,9281],[2,5,34457],[5,69149],[2,89,1949],
    [13,26777],[2,17,10273],[5,29,2417],[2,5,5,13,541],[352837],[2,177013],[101,3517],
    [2,5,29,1229],[5,37,1933],[2,17,61,173],[157,2293],[2,313,577],[5,72481],
    [2,5,13,2797],[97,3761],[2,197,929],[13,13,41,53],[2,5,5,7369],[5,17,4349]]
private def flPart19 : Array (List ℕ) := #[[2,185441],[233,1597],[2,73,2557],[5,173,433],[2,5,
    53,709],[277,1361],[2,281,673],
    [13,17,17,101],[2,5,38069],[5,5,15277],[2,13,14737],[269,1429],[2,29,61,109],
    [5,77377],[2,5,37,1049],[41,9497],[2,17,11489],[29,13513],[2,5,39313],[5,78877],
    [2,13,15217],[73,5437],[2,199081],[5,5,13,1229],[2,5,17,2357],[401957],[2,37,5449],
    [404497],[2,5,40577],[5,81409],[2,204161],[149,2749]]
private def flPart20 : Array (List ℕ) := #[[2,205441],[5,13,17,373],[2,5,5,8269],[414737],[2,
    13,16001],[417317],[2,5,41,1021],
    [5,137,613],[2,210601],[17,29,857],[2,313,677],[5,85021],[2,5,42641],[427717],
    [2,13,29,569],[157,2741],[2,5,5,89,97],[5,13,6661],[2,17,53,241],[37,61,193],
    [2,218461],[5,87649],[2,5,113,389],[353,1249],[2,41,5393],[53,8369],[2,5,17,2617],
    [5,5,13,1373],[2,223781],[593,757],[2,13,17317],[5,37,2441]]
private def flPart21 : Array (List ℕ) := #[[2,5,45293],[454277],[2,409,557],[17,26881],[2,5,
    45833],[5,89,1033],[2,29,7949],
    [462401],[2,13,17837],[5,5,5,61,61],[2,5,46649],[13,17,29,73],[2,234613],[470597],
    [2,5,109,433],[5,41,2309],[2,237361],[476101],[2,193,1237],[5,95773],[2,5,5,5,17,113],
    [13,37049],[2,241513],[484417],[2,5,13,37,101],[5,97441],[2,244301],[490001],
    [2,17,97,149],[5,98561],[2,5,73,677],[495617]]
private def flPart22 : Array (List ℕ) := #[[2,181,1373],[41,12157],[2,5,5,13,769],[5,29,3457],
    [2,37,6793],[13,17,2281],
    [2,252761],[5,53,1913],[2,5,29,1753],[509797],[2,255613],[512657],[2,5,101,509],
    [5,5,17,1213],[2,53,4877],[13,39877],[2,61,4261],[5,137,761],[2,5,13,4021],[293,1789],
    [2,269,977],[601,877],[2,5,17,3109],[5,105997],[2,41,6481],[109,4889],[2,397,673],
    [5,5,21433],[2,5,13,4133],[37,14561],[2,17,15889],[13,41669]]
private def flPart23 : Array (List ℕ) := #[[2,5,29,1873],[5,108929],[2,273061],[547601],[2,
    293,937],[5,29,3797],[2,5,5,61,181],
    [17,32561],[2,277513],[13,13,37,89],[2,5,41,1361],[5,317,353],[2,13,21577],[562501],
    [2,282001],[5,17,6653],[2,5,56701],[97,5861],[2,257,1109],[521,1097],[2,5,5,73,157],
    [5,114913],[2,13,22157],[577601],[2,17,17033],[5,13,8933],[2,5,58217],[583697],
    [2,53,5521],[29,20233],[2,5,89,661],[5,5,23593]]
private def flPart24 : Array (List ℕ) := #[[2,17,17393],[41,14461],[2,29,37,277],[5,13,53,
    173],[2,5,59753],[197,3041],
    [2,13,13,1777],[73,73,113],[2,5,60373],[5,17,7121],[2,303421],[608401],[2,304981],
    [5,5,61,401],[2,5,37,1657],[614657],[2,13,137,173],[17,36341],[2,5,241,257],
    [5,13,41,233],[2,149,2089],[281,2221],[2,312841],[5,125453],[2,5,5,12577],[229,2753],
    [2,17,29,641],[109,5813],[2,5,63521],[5,13,97,101],[2,319201],[29,29,761]]
private def flPart25 : Array (List ℕ) := #[[2,13,24677],[5,197,653],[2,5,17,3793],[61,10597],
    [2,457,709],[113,5749],
    [2,5,5,5,5,521],[5,37,3529],[2,229,1429],[509,1289],[2,13,41,617],[5,17,7757],
    [2,5,157,421],[13,50969],[2,332113],[665857],[2,5,66749],[5,5,5,53,101],[2,335381],
    [17,37,1069],[2,337021],[5,337,401],[2,5,67733],[13,29,1801],[2,53,6421],[682277],
    [2,5,13,5261],[5,137117],[2,17,17,29,41],[73,9437],[2,449,769],[5,5,27689]]
private def flPart26 : Array (List ℕ) := #[[2,5,69389],[349,1993],[2,89,3917],[701,997],[2,5,
    13,17,317],[5,140449],[2,109,3229],
    [13,54277],[2,353641],[5,141793],[2,5,5,61,233],[757,941],[2,37,9649],[17,42101],
    [2,5,71741],[5,143821],[2,73,4937],[13,149,373],[2,97,3733],[5,41,3541],
    [2,5,13,29,193],[17,42901],[2,365513],[89,8233],[2,5,5,37,397],[5,29,5077],
    [2,137,2693],[739601],[2,370661],[5,148609],[2,5,13,17,337],[746497]]
private def flPart27 : Array (List ℕ) := #[[2,61,6133],[13,57689],[2,5,75169],[5,5,30137],[2,
    377581],[41,18461],[2,17,53,421],
    [5,152077],[2,5,76213],[461,1657],[2,382813],[13,59029],[2,5,76913],[5,53,2909],
    [2,13,29717],[17,45553],[2,388081],[5,5,29,29,37],[2,5,77969],[193,4049],[2,391613],
    [181,4337],[2,5,29,2713],[5,17,9277],[2,13,113,269],[792101],[2,277,1433],
    [5,13,12241],[2,5,5,41,389],[37,21601],[2,97,4129],[281,2857]]
private def flPart28 : Array (List ℕ) := #[[2,5,17,4733],[5,161281],[2,101,4001],[241,3361],
    [2,405901],[5,13,12517],
    [2,5,73,1117],[61,13397],[2,13,17,17,109],[820837],[2,5,5,16453],[5,164893],
    [2,413141],[828101],[2,29,41,349],[5,166349],[2,5,83357],[17,157,313],[2,13,13,2477],
    [29,28933],[2,5,84089],[5,5,13,2593],[2,37,101,113],[846401],[2,424121],[5,17,73,137],
    [2,5,85193],[53,89,181],[2,427813],[61,14057],[2,5,85933],[5,13,13249]]
private def flPart29 : Array (List ℕ) := #[[2,431521],[864901],[2,13,17,37,53],[5,5,5,6949],
    [2,5,87049],[41,21277],[2,437113],
    [876097],[2,5,87797],[5,149,1181],[2,17,25933],[29,30469],[2,13,34057],[5,177473],
    [2,5,5,5,3557],[13,13,5273],[2,29,89,173],[894917],[2,5,89681],[5,17,97,109],
    [2,450301],[902501],[2,452201],[5,41,4421],[2,5,90821],[13,70009],[2,456013],
    [17,37,1453],[2,5,5,13,1409],[5,173,1061],[2,459841],[921601]]
private def flPart30 : Array (List ℕ) := #[[2,409,1129],[5,185089],[2,5,92737],[313,2969],[2,
    17,61,449],[933157],[2,5,13,7193],
    [5,5,37,1013],[2,29,16189],[13,157,461],[2,197,2393],[5,188957],[2,5,17,5569],
    [29,32713],[2,41,11593],[73,13049],[2,5,53,1801],[5,191297],[2,479221],[13,73877],
    [2,481181],[5,5,17,2269],[2,5,13,7433],[53,18269],[2,485113],[972197],[2,5,61,1597],
    [5,195229],[2,489061],[17,57653],[2,491041],[5,97,2029]]
private def flPart31 : Array (List ℕ) := #[[2,5,5,13,37,41],[269,3673],[2,73,6781],[13,137,
    557],[2,5,99401],[5,29,6869],
    [2,17,149,197],[101,9901],[2,501001],[5,113,1777],[2,5,29,3469],[1008017],
    [2,37,13649],[13,77849],[2,5,5,17,1193],[5,203213],[2,13,39157],[1020101],[2,511061],
    [5,257,797],[2,5,89,1153],[109,9433],[2,373,1381],[17,41,1481],[2,5,293,353],
    [5,5,41453],[2,13,39937],[101,10301],[2,233,2237],[5,13,16069],[2,5,229,457],
    [17,61681]]
private def fl (n : ℕ) : List ℕ := ((#[flPart0,flPart1,flPart2,flPart3,flPart4,flPart5,
    flPart6,flPart7,flPart8,flPart9,
    flPart10,flPart11,flPart12,flPart13,flPart14,flPart15,flPart16,flPart17,flPart18,
    flPart19,flPart20,flPart21,flPart22,flPart23,flPart24,flPart25,flPart26,flPart27,
    flPart28,flPart29,flPart30,flPart31] : Array (Array (List ℕ)))[n/32]!).getD (n%32) []
private def bnPart0 : Array ℕ := #[0,0,0,17,0,0,0,0,41,0,0,0,17,0,113,257,0,0,0,401,17,97,0,
    577,313,0,73,0,0,17,0,41]
private def bnPart1 : Array ℕ := #[0,89,0,1297,137,17,761,1601,0,353,0,0,0,73,17,0,1201,41,0,
    0,281,0,17,3137,0,673,0,0,0,
    769,0,17]
private def bnPart2 : Array ℕ := #[2113,0,449,0,0,0,2521,17,41,0,97,0,593,1217,3121,0,17,0,0,
    7057,0,569,0,0,17,0,41,0,0,
    0,4513,0]
private def bnPart3 : Array ℕ := #[0,17,0,73,0,2081,0,0,0,17,0,0,457,0,0,193,0,41,17,13457,0,
    0,73,14401,7321,0,17,15377,
    601,0,0,113]
private def bnPart4 : Array ℕ := #[0,0,0,17,0,0,0,0,0,0,0,17,0,0,409,89,10513,0,2161,337,17,0,
    0,0,0,641,41,24337,17,4993,
    12641,25601]
private def bnPart5 : Array ℕ := #[0,0,2657,0,0,17,0,1129,14281,0,0,97,41,17,15313,30977,241,
    6337,433,32401,0,0,17,33857,
    0,1193,0,0,337,2777,17,73]
private def bnPart6 : Array ℕ := #[0,617,0,41,3881,7841,19801,17,20201,8161,0,41617,0,0,857,
    17,21841,0,113,89,0,41,0,97,
    17,0,0,0,0,9857,0,50177]
private def bnPart7 : Array ℕ := #[17,3929,5153,281,2017,0,26681,2153,89,17,521,55697,41,
    11329,0,57601,113,17,0,0,0,73,0,
    0,0,0,17,977,0,433,41,65537]
private def bnPart8 : Array ℕ := #[1321,13313,17,67601,0,13729,0,69697,73,409,7129,17,97,0,
    36721,0,257,193,0,17,7673,41,
    38921,78401,0,0,8009,80657,17,521,0,313]
private def bnPart9 : Array ℕ := #[41761,2273,3257,0,17,0,0,41,0,17761,0,90001,89,17,0,0,193,
    0,0,0,0,17,137,0,97,0,0,0,0,
    809,17,0]
private def bnPart10 : Array ℕ := #[51521,89,10433,113,0,0,17,0,54121,8377,1889,4409,0,281,
    56113,17,41,73,1553,115601,
    1097,0,0,17,59513,9209,12041,457,0,0,0,0]
private def bnPart11 : Array ℕ := #[17,113,1033,0,0,25633,0,41,17,26209,13177,0,2297,97,0,
    5417,0,17,0,2129,13913,137,
    70313,0,233,17,0,0,401,449,0,147457]
private def bnPart12 : Array ℕ := #[0,0,17,0,2609,89,76441,73,3089,0,17,156817,15761,0,79601,
    160001,41,32321,0,17,0,0,
    3313,0,83641,97,73,17,0,1697,86113,0]
private def bnPart13 : Array ℕ := #[0,241,41,176401,17,35617,617,0,90313,1049,18233,0,17,0,0,
    0,0,14489,0,190097,113,17,0,
    193601,97241,41,0,197137,0,17,0,137]
private def bnPart14 : Array ℕ := #[100801,0,0,1409,20521,3889,17,0,4177,41953,0,41,0,42689,
    17,215297,73,0,113,8761,1009,
    0,110921,17,1721,0,3049,601,0,45697,89,17]
private def bnPart15 : Array ℕ := #[0,0,41,73,337,18169,641,0,17,0,809,0,0,881,0,246017,17,
    193,0,89,41,0,0,0,0,17,97,0,
    281,8969,137,0]
private def bnPart16 : Array ℕ := #[0,17,0,449,26729,0,134681,0,135721,54497,17,41,10601,337,
    0,4289,139921,257,17,11321,
    28409,9833,143113,287297,0,73,5009,17,11257,41,5897,295937]
private def bnPart17 : Array ℕ := #[148513,241,29921,17,4073,113,0,409,577,23609,233,309137,
    17,62273,156241,97,0,0,0,0,17,
    457,2473,89,161881,0,0,0,32833,17,165313,331777]
private def bnPart18 : Array ℕ := #[0,0,0,113,0,17,41,341057,137,9281,34457,0,89,26777,17,
    2417,0,0,0,0,0,0,17,0,313,72481,
    0,97,929,41,7369,17]
private def bnPart19 : Array ℕ := #[185441,233,73,433,0,1361,281,17,0,0,14737,0,0,77377,1049,
    41,17,13513,39313,0,15217,73,
    199081,0,17,0,5449,404497,40577,81409,204161,0]
private def bnPart20 : Array ℕ := #[205441,17,0,414737,16001,0,41,137,210601,17,313,0,42641,0,
    569,0,89,0,17,193,0,87649,
    113,353,41,8369,17,0,0,593,0,2441]
private def bnPart21 : Array ℕ := #[0,0,409,17,45833,89,0,462401,0,0,46649,17,0,0,433,41,
    237361,0,193,0,17,37049,241513,
    484417,0,97441,0,490001,17,98561,73,495617]
private def bnPart22 : Array ℕ := #[0,41,769,3457,6793,17,252761,1913,1753,0,0,512657,0,17,0,
    0,0,137,0,0,977,601,17,0,41,
    4889,673,21433,0,14561,17,0]
private def bnPart23 : Array ℕ := #[1873,108929,0,547601,937,0,0,17,277513,89,41,353,21577,0,
    282001,17,0,97,257,521,73,
    114913,0,577601,17,0,58217,583697,5521,20233,89,23593]
private def bnPart24 : Array ℕ := #[17,41,0,0,59753,3041,1777,73,0,17,0,608401,0,401,1657,
    614657,137,17,241,41,2089,281,
    312841,0,12577,2753,17,0,63521,97,319201,761]
private def bnPart25 : Array ℕ := #[0,0,17,0,457,113,521,3529,0,1289,41,17,0,50969,332113,
    665857,0,0,0,17,0,337,0,1801,0,
    0,0,0,17,73,449,27689]
private def bnPart26 : Array ℕ := #[0,1993,89,0,17,140449,0,0,353641,141793,233,0,9649,17,0,0,
    73,0,97,41,193,17,365513,89,
    0,0,137,739601,0,148609,17,746497]
private def bnPart27 : Array ℕ := #[0,57689,75169,30137,0,41,17,0,0,1657,0,0,76913,0,0,17,
    388081,0,77969,193,0,4337,2713,
    17,113,0,1433,12241,41,21601,97,281]
private def bnPart28 : Array ℕ := #[17,161281,4001,241,0,0,73,0,17,0,0,0,0,0,41,0,0,17,0,0,
    84089,2593,113,846401,424121,
    17,85193,89,0,14057,0,13249]
private def bnPart29 : Array ℕ := #[431521,0,17,0,87049,41,437113,876097,0,0,17,0,34057,
    177473,0,5273,89,0,89681,17,0,0,
    452201,41,0,70009,0,17,1409,0,459841,921601]
private def bnPart30 : Array ℕ := #[409,185089,92737,313,17,0,7193,0,0,0,2393,0,17,32713,41,
    73,1801,191297,0,0,0,17,7433,
    0,485113,0,0,0,0,17,491041,97]
private def bnPart31 : Array ℕ := #[41,3673,73,137,99401,0,17,0,501001,113,0,1008017,13649,
    77849,17,0,0,0,0,257,89,9433,0,
    17,353,0,39937,0,233,0,457,17]
private def bn (n : ℕ) : ℕ := ((#[bnPart0,bnPart1,bnPart2,bnPart3,bnPart4,bnPart5,bnPart6,
    bnPart7,bnPart8,bnPart9,
    bnPart10,bnPart11,bnPart12,bnPart13,bnPart14,bnPart15,bnPart16,bnPart17,bnPart18,
    bnPart19,bnPart20,bnPart21,bnPart22,bnPart23,bnPart24,bnPart25,bnPart26,bnPart27,
    bnPart28,bnPart29,bnPart30,bnPart31] : Array (Array ℕ))[n/32]!).getD (n%32) 0
/-- **Stored prime factorization of $n^2+1$**, as a list read from a table; the theorem proves
that it is a permutation of Mathlib's `Nat.primeFactorsList` of `value i`. -/
public def factors (i : I) : List ℕ := fl i.val
/-- **Stored obstruction**: the least prime $p\equiv1\pmod 8$ dividing $n^2+1$, or $0$ when there
is none, read from a table; the theorem proves this description. -/
public def obstruction (i : I) : ℕ := bn i.val
/-- **Fine condition**: the stored obstruction is $0$. The theorem proves that this holds exactly
when every odd prime divisor of $n^2+1$ is congruent to $5$ modulo $8$. -/
public abbrev fine (i : I) := obstruction i=0
/-- **Coarse condition**: the stored obstruction is $0$ or exceeds $1024$, that is, no prime
$p\le1024$ with $p\equiv1\pmod8$ divides $n^2+1$ (proved in the theorem). -/
public abbrev coarse (i : I) := obstruction i=0 ∨ 1024<obstruction i
/-- **Number of odd prime factors** of $n^2+1$ counted with multiplicity, read from `factors`. -/
public def omegaOdd (i : I) := ((factors i).filter (fun p => p%2=1)).length
/-- **Counts by residue**: entry $r$ is the number of fine $n$ with $n\equiv r\pmod 8$. -/
public def residues : Fin 8 → ℕ := ![42,49,54,53,48,52,39,43]
/-- **Counts by number of odd prime factors**: entry $k$ is the number of fine $n$ for which
$n^2+1$ has $k$ odd prime factors with multiplicity. -/
public def multiplicities : Fin 6 → ℕ := ![1,119,161,73,20,6]
private def primeTest (q : ℕ) : Bool := let t:=q.sqrt
  decide (2≤q ∧ t≤1024) && ((List.range (t/32+1)).all fun i =>
    (List.range 32).all fun j => let d:=32*i+j; decide (d<2 ∨ t<d ∨ q%d≠0))
private lemma primeProof (q : ℕ) (h : primeTest q = true) : q.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  apply Nat.prime_def_le_sqrt.mpr; refine ⟨h.1.1,?_⟩; intro d hd hle dv
  have e : 32*(d/32)+d%32=d := by omega
  have pp:=h.2 (d/32) (List.mem_range.mpr (by omega)) (d%32)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [e] at pp; rcases pp with h|h|h
  · omega
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd dv)
private def checked (i : I) := let L:=factors i; let b:=obstruction i
  decide (L.prod=value i) && L.all primeTest &&
    L.all (fun p => decide (p=2 ∨ p%8=1 ∨ p%8=5)) &&
    (if b=0 then L.all (fun p => decide (p=2 ∨ p%8=5)) else
      decide (b∈L ∧ b%8=1) && L.all (fun p => decide (p%8≠1 ∨ b≤p)))
private lemma cert0 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (0+k.val))=true := by decide +kernel
private lemma cert1 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (32+k.val))=true := by decide +kernel
private lemma cert2 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (64+k.val))=true := by decide +kernel
private lemma cert3 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (96+k.val))=true := by decide +kernel
private lemma cert4 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (128+k.val))=true := by decide +kernel
private lemma cert5 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (160+k.val))=true := by decide +kernel
private lemma cert6 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (192+k.val))=true := by decide +kernel
private lemma cert7 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (224+k.val))=true := by decide +kernel
private lemma cert8 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (256+k.val))=true := by decide +kernel
private lemma cert9 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (288+k.val))=true := by decide +kernel
private lemma cert10 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (320+k.val))=true := by decide +kernel
private lemma cert11 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (352+k.val))=true := by decide +kernel
private lemma cert12 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (384+k.val))=true := by decide +kernel
private lemma cert13 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (416+k.val))=true := by decide +kernel
private lemma cert14 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (448+k.val))=true := by decide +kernel
private lemma cert15 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (480+k.val))=true := by decide +kernel
private lemma cert16 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (512+k.val))=true := by decide +kernel
private lemma cert17 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (544+k.val))=true := by decide +kernel
private lemma cert18 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (576+k.val))=true := by decide +kernel
private lemma cert19 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (608+k.val))=true := by decide +kernel
private lemma cert20 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (640+k.val))=true := by decide +kernel
private lemma cert21 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (672+k.val))=true := by decide +kernel
private lemma cert22 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (704+k.val))=true := by decide +kernel
private lemma cert23 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (736+k.val))=true := by decide +kernel
private lemma cert24 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (768+k.val))=true := by decide +kernel
private lemma cert25 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (800+k.val))=true := by decide +kernel
private lemma cert26 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (832+k.val))=true := by decide +kernel
private lemma cert27 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (864+k.val))=true := by decide +kernel
private lemma cert28 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (896+k.val))=true := by decide +kernel
private lemma cert29 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (928+k.val))=true := by decide +kernel
private lemma cert30 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (960+k.val))=true := by decide +kernel
private lemma cert31 : ∀ k : Fin 32, checked (Fin.ofNat 1024 (992+k.val))=true := by decide +kernel
private lemma cert (i : I) : checked i=true := by
  let r : Fin 32 := ⟨i.val/32,by omega⟩; let k : Fin 32 := ⟨i.val%32,Nat.mod_lt _ (by decide)⟩
  have e : Fin.ofNat 1024 (32*r.val+k.val)=i := by apply Fin.ext; dsimp [r,k,Fin.ofNat]; omega
  rw [←e]; generalize r=t; fin_cases t
  · exact cert0 k
  · exact cert1 k
  · exact cert2 k
  · exact cert3 k
  · exact cert4 k
  · exact cert5 k
  · exact cert6 k
  · exact cert7 k
  · exact cert8 k
  · exact cert9 k
  · exact cert10 k
  · exact cert11 k
  · exact cert12 k
  · exact cert13 k
  · exact cert14 k
  · exact cert15 k
  · exact cert16 k
  · exact cert17 k
  · exact cert18 k
  · exact cert19 k
  · exact cert20 k
  · exact cert21 k
  · exact cert22 k
  · exact cert23 k
  · exact cert24 k
  · exact cert25 k
  · exact cert26 k
  · exact cert27 k
  · exact cert28 k
  · exact cert29 k
  · exact cert30 k
  · exact cert31 k
private lemma correct (i : I) : (factors i).Perm (value i).primeFactorsList ∧
    (∀ p∈factors i,p=2 ∨ p%8=1 ∨ p%8=5) ∧
    (if obstruction i=0 then ∀ p∈factors i,p=2 ∨ p%8=5 else
      obstruction i∈factors i ∧ obstruction i%8=1 ∧ ∀ p∈factors i,p%8≠1 ∨ obstruction i≤p) := by
  have h:=cert i; unfold checked at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨Nat.primeFactorsList_unique h.1.1.1 (fun p hp => primeProof p (h.1.1.2 p hp)),h.1.2,?_⟩
  split <;> rename_i b
  · simpa [b] using h.2
  · simpa [b,and_assoc] using h.2
private lemma belongs (i : I) (p : ℕ) : p∈factors i ↔ p.Prime ∧ p∣value i :=
  (correct i).1.mem_iff.trans (Nat.mem_primeFactorsList (by simp [value]))
private lemma least (i : I) (h : obstruction i ≠ 0) : (obstruction i).Prime ∧
    obstruction i∣value i ∧ obstruction i%8=1 ∧ ∀ p,p.Prime → p∣value i → p%8=1 →
      obstruction i≤p := by
  have q:=(correct i).2.2; rw [ite_eq_right h] at q; have g:=(belongs ..).mp q.1
  exact ⟨g.1,g.2,q.2.1,fun p hp hd hm => (q.2.2 p ((belongs ..).mpr ⟨hp,hd⟩)).resolve_left
    (not_not.mpr hm)⟩
private lemma fineIff (i : I) : fine i ↔ ∀ p,p.Prime → p∣value i → p≠2 → p%8=5 := by
  constructor
  · intro h p hp hd hn; have g:=(correct i).2.2; rw [ite_eq_left h] at g
    exact (g p ((belongs ..).mpr ⟨hp,hd⟩)).resolve_left hn
  · intro h; by_contra e; have q:=least i e; have t:=q.2.2.1
    have ne : obstruction i≠2 := by omega
    have f:=h _ q.1 q.2.1 ne; omega
private lemma coarseIff (i : I) : coarse i ↔ ∀ p,p.Prime → p∣value i → p%8=1 → 1024<p := by
  constructor
  · rintro (h|h) p hp hd hm
    · have a:=(fineIff i).mp h p hp hd (by omega); omega
    · exact lt_of_lt_of_le h ((least i (by omega)).2.2.2 p hp hd hm)
  · intro h; by_cases e:obstruction i=0
    · exact Or.inl e
    · have q:=least i e; exact Or.inr (h _ q.1 q.2.1 q.2.2.1)
end SquarePlusOne
open SquarePlusOne

/-- **Odd prime factors of one more than a square through 1024.**
For $1\le n\le1024$, exactly 380 integers have every odd prime divisor of $n^2+1$
congruent to 5 modulo 8. The counts at residues $0,\ldots,7$ modulo 8 are
$42,49,54,53,48,52,39,43$. Among the 380 integers, the counts with $0,1,2,3,4,5$ odd
prime factors with multiplicity are $1,119,161,73,20,6$. Testing only primes up to 1024
leaves 677 candidates. Exactly 297 of them have a larger obstructing prime. The first
three are $36,40,49$, with least obstructions $1297,1601,1201$. The greatest least
obstruction is 1008017, attained only at $n=1004$.

Source: Frank Calegari, post of 29 May 2016, in *Persiflage: Math Blog Posts* (a compilation of
posts 2012–2024; no version stated),
[§78, “Prime divisors of polynomials”, pp. 161–162, Question 78.1](https://www.math.uchicago.edu/~fcale/papers/blog.pdf#page=161). -/
public theorem odd_prime_factors_of_one_more_than_a_square_through_1024 :
    (∀ i,fine i ↔ ∀ p,p.Prime → p∣value i → p≠2 → p%8=5) ∧
    (∀ i,coarse i ↔ ∀ p,p.Prime → p∣value i → p%8=1 → 1024<p) ∧
    (∀ i,(factors i).Perm (value i).primeFactorsList) ∧
    (∀ i,obstruction i≠0 → (obstruction i).Prime ∧ obstruction i∣value i ∧ obstruction i%8=1 ∧
      ∀ p,p.Prime → p∣value i → p%8=1 → obstruction i≤p) ∧
    (Finset.univ.filter fine).card=380 ∧ (Finset.univ.filter coarse).card=677 ∧
    (Finset.univ.filter fun i => coarse i ∧ ¬fine i).card=297 ∧
    (∀ r : Fin 8,(Finset.univ.filter fun i => fine i ∧ arg i%8=r.val).card=residues r) ∧
    (∀ k : Fin 6,(Finset.univ.filter fun i => fine i ∧ omegaOdd i=k.val).card=multiplicities k) ∧
    (∀ i,fine i → omegaOdd i≤5) ∧
    (∀ i,arg i≤49 → (coarse i ∧ ¬fine i ↔ arg i=36 ∨ arg i=40 ∨ arg i=49)) ∧
    (obstruction 35,obstruction 39,obstruction 48)=(1297,1601,1201) ∧
    (∀ i,obstruction i≤1008017 ∧ (obstruction i=1008017 ↔ arg i=1004)) :=
  ⟨fineIff,coarseIff,fun i => (correct i).1,least,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩
end MetaMathlibExt

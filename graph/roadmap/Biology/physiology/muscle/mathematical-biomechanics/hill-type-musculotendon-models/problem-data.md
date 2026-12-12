# Problem Data

Data for `M > 0` muscles and `K > 0` joints on a time interval `t₀ < tf`:
inverse-dynamics torques `T_IDk(t)`, moment arms `d_mk(t)`, an ideal-actuator
strength `T_max`, a weight `w > 0`, an activation law, per-muscle force curves
`f_t`, `f_act`, `f_v`, `f_pas`, contraction laws `f_1, …, f_4`, muscle–tendon
lengths `l_MT(t)`, and for each muscle positive `l_T^s`, `l_M^0`, `v_M^max` and
`F_M^0` plus an angle `α_0`, with a force-rate scale `s_F > 0`.
The activation law takes excitation followed by activation; contraction laws take
activation followed by their normalized state and, when implicit, their extra control.
Muscle and time arguments allow the laws to include prescribed geometry and scaling.

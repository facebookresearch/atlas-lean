# Strong EMBase Change

For monads `T` on `C` and `S` on `D` and `F : C ⥤ D`, an invertible natural comparison
`λ : F ⋙ S ≅ T ⋙ F` between functors `C ⥤ D`. Its forward map satisfies for every `X : C`:

$$\eta^S_{FX} \gg \lambda_X = F(\eta^T_X),$$



$$\mu^S_{FX} \gg \lambda_X = S(\lambda_X) \gg \lambda_{TX} \gg F(\mu^T_X).$$

The structure extends `EMBaseChange` with invertibility of that same comparison.

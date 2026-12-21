# EMBase Change

For monads `T` on `C` and `S` on `D` and a carrier functor `F : C ⥤ D`, a natural
comparison `λ : F ⋙ S ⟶ T ⋙ F` between functors `C ⥤ D`, satisfying for every `X : C`:

$$\eta^S_{FX} \gg \lambda_X = F(\eta^T_X),$$



$$\mu^S_{FX} \gg \lambda_X = S(\lambda_X) \gg \lambda_{TX} \gg F(\mu^T_X).$$

These are the unit and multiplication axioms for the monad comparison.

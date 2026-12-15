/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Classes

/-!
# Explicit generators of the plane point groups

This file names the elements of `GL₂(ℤ)` that generate the representative point groups of
`MathlibExt.Geometry.Wallpaper.PointGroupClass`, with their matrices as `simp` lemmas and the
relations between them used in the classification.

* Rotations: `MathlibExt.Geometry.Wallpaper.GL2.r2 = -1`, `r3`, `r4`, `r6` of orders 2, 3, 4, 6.
* Reflections: `MathlibExt.Geometry.Wallpaper.GL2.mx = diag(1, -1)`, `nmx = diag(-1, 1)`, the
  coordinate swap `sw` and `nsw = -sw`.
-/

@[expose] public section

namespace MathlibExt.Geometry.Wallpaper

namespace GL2

/-- **The half turn $r_2$ in $\mathrm{GL}_2(\mathbb{Z})$.** The element
$r_2 = -1 = \begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix}$ of $\mathrm{GL}_2(\mathbb{Z})$, its own
inverse.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
def r2 : GL (Fin 2) ℤ := ⟨!![-1, 0; 0, -1], !![-1, 0; 0, -1], by decide, by decide⟩

/-- **The matrix $r_3$ in $\mathrm{GL}_2(\mathbb{Z})$.** The element
$r_3 = \begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$ of $\mathrm{GL}_2(\mathbb{Z})$, with inverse
$\begin{pmatrix} -1 & 1 \\ -1 & 0 \end{pmatrix}$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
def r3 : GL (Fin 2) ℤ := ⟨!![0, -1; 1, -1], !![-1, 1; -1, 0], by decide, by decide⟩

/-- **The quarter turn $r_4$ in $\mathrm{GL}_2(\mathbb{Z})$.** The element
$r_4 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ of $\mathrm{GL}_2(\mathbb{Z})$, with inverse
$\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
def r4 : GL (Fin 2) ℤ := ⟨!![0, -1; 1, 0], !![0, 1; -1, 0], by decide, by decide⟩

/-- **The matrix $r_6$ in $\mathrm{GL}_2(\mathbb{Z})$.** The element
$r_6 = \begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix}$ of $\mathrm{GL}_2(\mathbb{Z})$, with inverse
$\begin{pmatrix} 0 & 1 \\ -1 & 1 \end{pmatrix}$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
def r6 : GL (Fin 2) ℤ := ⟨!![1, -1; 1, 0], !![0, 1; -1, 1], by decide, by decide⟩

/-- **The reflection $m$ in $\mathrm{GL}_2(\mathbb{Z})$.** The element
$m = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ of $\mathrm{GL}_2(\mathbb{Z})$, its own inverse.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
def mx : GL (Fin 2) ℤ := ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by decide, by decide⟩

/-- **The reflection $-m$ in $\mathrm{GL}_2(\mathbb{Z})$.** The element
$\begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}$ of $\mathrm{GL}_2(\mathbb{Z})$, its own inverse.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
def nmx : GL (Fin 2) ℤ := ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by decide, by decide⟩

/-- **The coordinate swap $s$ in $\mathrm{GL}_2(\mathbb{Z})$.** The element
$s = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ of $\mathrm{GL}_2(\mathbb{Z})$, which exchanges
the two coordinates and is its own inverse.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
def sw : GL (Fin 2) ℤ := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩

/-- **The reflection $-s$ in $\mathrm{GL}_2(\mathbb{Z})$.** The element
$\begin{pmatrix} 0 & -1 \\ -1 & 0 \end{pmatrix}$ of $\mathrm{GL}_2(\mathbb{Z})$, its own inverse.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
def nsw : GL (Fin 2) ℤ := ⟨!![0, -1; -1, 0], !![0, -1; -1, 0], by decide, by decide⟩

/-- **The matrix of the half turn $r_2$.** The element $r_2$ of $\mathrm{GL}_2(\mathbb{Z})$ has
underlying integer matrix $\begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix}$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
@[simp] theorem val_r2 : (r2 : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; 0, -1] := rfl

/-- **The matrix of $r_3$.** The element $r_3$ of $\mathrm{GL}_2(\mathbb{Z})$ has underlying integer
matrix $\begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
@[simp] theorem val_r3 : (r3 : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, -1] := rfl

/-- **The matrix of the quarter turn $r_4$.** The element $r_4$ of $\mathrm{GL}_2(\mathbb{Z})$ has
underlying integer matrix $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
@[simp] theorem val_r4 : (r4 : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := rfl

/-- **The matrix of $r_6$.** The element $r_6$ of $\mathrm{GL}_2(\mathbb{Z})$ has underlying integer
matrix $\begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix}$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
@[simp] theorem val_r6 : (r6 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 1, 0] := rfl

/-- **The matrix of the reflection $m$.** The element $m$ of $\mathrm{GL}_2(\mathbb{Z})$ has
underlying integer matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
@[simp] theorem val_mx : (mx : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, -1] := rfl

/-- **The matrix of the reflection $-m$.** The element $-m$ of $\mathrm{GL}_2(\mathbb{Z})$ has
underlying integer matrix $\begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
@[simp] theorem val_nmx : (nmx : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; 0, 1] := rfl

/-- **The matrix of the coordinate swap $s$.** The element $s$ of $\mathrm{GL}_2(\mathbb{Z})$ has
underlying integer matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
@[simp] theorem val_sw : (sw : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; 1, 0] := rfl

/-- **The matrix of the reflection $-s$.** The element $-s$ of $\mathrm{GL}_2(\mathbb{Z})$ has
underlying integer matrix $\begin{pmatrix} 0 & -1 \\ -1 & 0 \end{pmatrix}$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
@[simp] theorem val_nsw : (nsw : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; -1, 0] := rfl

/-! Relations between the generators. -/

/-- **The reflection $m$ is an involution.** In $\mathrm{GL}_2(\mathbb{Z})$, the element
$m = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ satisfies $m^2 = 1$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
theorem mx_mul_self : mx * mx = 1 := Units.ext (by decide)

/-- **The reflection $-m$ is an involution.** In $\mathrm{GL}_2(\mathbb{Z})$, the element
$-m = \begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}$ satisfies $(-m)^2 = 1$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
theorem nmx_mul_self : nmx * nmx = 1 := Units.ext (by decide)

/-- **The coordinate swap $s$ is an involution.** In $\mathrm{GL}_2(\mathbb{Z})$, the element
$s = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ satisfies $s^2 = 1$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
theorem sw_mul_self : sw * sw = 1 := Units.ext (by decide)

/-- **The reflection $-s$ is an involution.** In $\mathrm{GL}_2(\mathbb{Z})$, the element
$-s = \begin{pmatrix} 0 & -1 \\ -1 & 0 \end{pmatrix}$ satisfies $(-s)^2 = 1$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
theorem nsw_mul_self : nsw * nsw = 1 := Units.ext (by decide)

/-- **The half turn times the reflection $m$.** In $\mathrm{GL}_2(\mathbb{Z})$, with $r_2 = -1$ and
$m = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$, the product $r_2 m$ is
$\begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
theorem r2_mul_mx : r2 * mx = nmx := Units.ext (by decide)

/-- **The half turn times the coordinate swap.** In $\mathrm{GL}_2(\mathbb{Z})$, with $r_2 = -1$ and
$s = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, the product $r_2 s$ is
$\begin{pmatrix} 0 & -1 \\ -1 & 0 \end{pmatrix}$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries. -/
theorem r2_mul_sw : r2 * sw = nsw := Units.ext (by decide)

end GL2

end MathlibExt.Geometry.Wallpaper
